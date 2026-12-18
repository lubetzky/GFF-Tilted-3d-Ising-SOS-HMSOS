-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionChartQuantitative
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdmissible
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeZeros
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform witnesses for the Kasteleyn source data on compact weight sets

§5.5.2 [`sec:finite-volume-sources`], asserts that "the constants below are uniform
in `θ` and in the allowed torus shapes, with common bounds on the compact liquid weight set". For the moving first-step family this is the statement that one pair
`s₀ = b⋆` is admissible (`DressedSourceFastAdmissible`) for every weight of the set, the requirement
that the uniform matched-flow node `MatchedBulkFlowUniformStatement` places on its constants.

The Kasteleyn symbol is `μ_w(p) = a + b e^{ip₁} + c e^{ip₂}` with `max(a,b,c) = 1`. Its derivative is
`2`-Lipschitz and its gradient coordinates have norm at most `1`, for every liquid weight. The
determinant of the differential at the plus root is `bc sin(θ₁ + θ₂)` up to sign and the separation
of the roots is `min(2θ₁, 2(π − θ₁))`; both are continuous positive functions of the weight
coordinates on the open liquid region, hence bounded below on a compact set. The Gevrey constants
come from the weight-independent phases. With these inputs, `dressedSourceWitness_of_bounds` gives
witnesses with common constants, and `dressedSourceFastAdmissible_uniform_of_witnessBounds` gives
the uniform admissible scale (`kasteleynDressedSourceFastAdmissible_uniform`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-! ### Weight-independent bounds for the Kasteleyn symbol -/

private theorem liquidWeight_b_le_one (w : LiquidHoneycombWeights) : w.b ≤ 1 :=
  ((le_max_left w.b w.c).trans (le_max_right w.a _)).trans_eq w.max_eq_one

private theorem liquidWeight_c_le_one (w : LiquidHoneycombWeights) : w.c ≤ 1 :=
  ((le_max_right w.b w.c).trans (le_max_right w.a _)).trans_eq w.max_eq_one

private theorem liquidWeight_a_le_one (w : LiquidHoneycombWeights) : w.a ≤ 1 :=
  (le_max_left w.a _).trans_eq w.max_eq_one

theorem kasteleynBareDispersion_fderiv (w : LiquidHoneycombWeights) (z : ℂ) :
    fderiv ℝ (kasteleynBareDispersion w).μ z = kasteleynBareDifferential w z :=
  (kasteleynBareDispersion_hasFDerivAt w z).fderiv

private theorem norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.I * (y : ℂ) + Complex.I * ((x - y : ℝ) : ℂ) = Complex.I * (x : ℂ) := by
    push_cast; ring
  have e : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, he, mul_one]
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

/-- The derivative of the Kasteleyn symbol is `2`-Lipschitz, uniformly in the liquid weight. -/
theorem kasteleynBareDifferential_sub_norm_le (w : LiquidHoneycombWeights) (z z' : ℂ) :
    ‖kasteleynBareDifferential w z - kasteleynBareDifferential w z'‖ ≤ 2 * ‖z - z'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have e : (kasteleynBareDifferential w z - kasteleynBareDifferential w z') h =
      (h.re : ℂ) * ((w.b : ℂ) * Complex.I *
          (Complex.exp (Complex.I * (z.re : ℂ)) - Complex.exp (Complex.I * (z'.re : ℂ)))) +
        (h.im : ℂ) * ((w.c : ℂ) * Complex.I *
          (Complex.exp (Complex.I * (z.im : ℂ)) - Complex.exp (Complex.I * (z'.im : ℂ)))) := by
    simp [kasteleynBareDifferential]
    ring
  have hb0 : 0 ≤ w.b := w.b_pos.le
  have hc0 : 0 ≤ w.c := w.c_pos.le
  have hb1 := liquidWeight_b_le_one w
  have hc1 := liquidWeight_c_le_one w
  have hre : |z.re - z'.re| ≤ ‖z - z'‖ := by
    simpa using Complex.abs_re_le_norm (z - z')
  have him : |z.im - z'.im| ≤ ‖z - z'‖ := by
    simpa using Complex.abs_im_le_norm (z - z')
  have t1 : ‖(h.re : ℂ) * ((w.b : ℂ) * Complex.I *
      (Complex.exp (Complex.I * (z.re : ℂ)) - Complex.exp (Complex.I * (z'.re : ℂ))))‖ ≤
      ‖h‖ * ‖z - z'‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0, mul_one]
    have hx := norm_exp_I_sub_exp_I_le z.re z'.re
    have hhr : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
    calc |h.re| * (w.b * ‖Complex.exp (Complex.I * (z.re : ℂ)) -
          Complex.exp (Complex.I * (z'.re : ℂ))‖)
        ≤ ‖h‖ * (1 * ‖z - z'‖) := by
          gcongr
          exact hx.trans hre
      _ = ‖h‖ * ‖z - z'‖ := by ring
  have t2 : ‖(h.im : ℂ) * ((w.c : ℂ) * Complex.I *
      (Complex.exp (Complex.I * (z.im : ℂ)) - Complex.exp (Complex.I * (z'.im : ℂ))))‖ ≤
      ‖h‖ * ‖z - z'‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0, mul_one]
    have hx := norm_exp_I_sub_exp_I_le z.im z'.im
    have hhi : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
    calc |h.im| * (w.c * ‖Complex.exp (Complex.I * (z.im : ℂ)) -
          Complex.exp (Complex.I * (z'.im : ℂ))‖)
        ≤ ‖h‖ * (1 * ‖z - z'‖) := by
          gcongr
          exact hx.trans him
      _ = ‖h‖ * ‖z - z'‖ := by ring
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖h‖ * ‖z - z'‖ + ‖h‖ * ‖z - z'‖ := add_le_add t1 t2
    _ = 2 * ‖z - z'‖ * ‖h‖ := by ring

/-- The gradient coordinates of the Kasteleyn symbol. -/
theorem kasteleynBareGradientCoordinates (w : LiquidHoneycombWeights) (p : ℂ) :
    bareGradientCoordinates (kasteleynBareDispersion w) p =
      ((w.b : ℂ) * Complex.I * Complex.exp (Complex.I * (p.re : ℂ)),
        (w.c : ℂ) * Complex.I * Complex.exp (Complex.I * (p.im : ℂ))) := by
  simp [bareGradientCoordinates, kasteleynBareDispersion_fderiv, kasteleynBareDifferential]

/-- The gradient coordinates of the Kasteleyn symbol have norm at most `1`. -/
theorem kasteleynBareGradientCoordinates_norm_le (w : LiquidHoneycombWeights) (p : ℂ) :
    ‖bareGradientCoordinates (kasteleynBareDispersion w) p‖ ≤ 1 := by
  rw [kasteleynBareGradientCoordinates, Prod.norm_def]
  apply max_le
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_exp_I_mul_ofReal,
      Real.norm_eq_abs, abs_of_pos w.b_pos]
    linarith [liquidWeight_b_le_one w]
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_exp_I_mul_ofReal,
      Real.norm_eq_abs, abs_of_pos w.c_pos]
    linarith [liquidWeight_c_le_one w]

/-- The chart determinant of the Kasteleyn differential is the Jacobian determinant. -/
theorem kasteleynBareGradient_det (w : LiquidHoneycombWeights) (p : ℂ) :
    (dressedChartCoordinateMatrix (bareGradientCoordinates (kasteleynBareDispersion w) p)).det =
      kasteleynJacobianDeterminant w (p.re, p.im) := by
  rw [kasteleynBareGradientCoordinates]
  simp [dressedChartCoordinateMatrix, Matrix.det_fin_two_of, kasteleynJacobianDeterminant,
    Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]

/-- **Weight-independent Gevrey-two constants** for the Kasteleyn symbol (§5.4.1 [`sec:infrared-scales`]): the constants come from the two phases `e^{ik₁}, e^{ik₂}`, which do not depend on the
weight. -/
theorem kasteleynSymbol_gevrey_uniform :
    ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ∀ (w : LiquidHoneycombWeights) (n : ℕ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w) q‖ ≤ A * ρ ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  let L₁ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let L₂ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL₁ : ∀ q, (L₁ q).re = 0 := by intro q; simp [L₁]
  have hL₂ : ∀ q, (L₂ q).re = 0 := by intro q; simp [L₂]
  let ρ : ℝ := max (max ‖L₁‖ ‖L₂‖) 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  refine ⟨3, ρ, by norm_num, by linarith, ?_⟩
  intro w n q
  have hE₁ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Complex.exp (L₁ q)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp L₁.contDiff
  have hE₂ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Complex.exp (L₂ q)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp L₂.contDiff
  have hsym : kasteleynSymbol w = (fun _ : ℝ × ℝ => (w.a : ℂ)) +
      ((fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) +
        (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q))) := by
    funext k
    simp [kasteleynSymbol, L₁, L₂, add_assoc]
  have hb' : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) :=
    hE₁.const_smul (w.b : ℂ)
  have hc' : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q)) :=
    hE₂.const_smul (w.c : ℂ)
  have hb : ContDiff ℝ n (fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) :=
    hb'.of_le (by simp)
  have hc : ContDiff ℝ n (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q)) :=
    hc'.of_le (by simp)
  have hconst : ‖iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (w.a : ℂ)) q‖ ≤ 1 := by
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos w.a_pos]
      exact liquidWeight_a_le_one w
    | succ n =>
      simp [iteratedFDeriv_succ_const]
  have h₁ : ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) q‖ ≤ ρ ^ n := by
    rw [iteratedFDeriv_const_smul_apply' (hE₁.contDiffAt.of_le (by simp)), norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.b_pos]
    have hx := firstIntegration_phase_iteratedFDeriv_bound L₁ hL₁ n q
    have hpow : ‖L₁‖ ^ n ≤ ρ ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_left _ _)) _
    calc w.b * ‖iteratedFDeriv ℝ n (fun q => Complex.exp (L₁ q)) q‖ ≤ 1 * ρ ^ n := by
          gcongr
          · exact liquidWeight_b_le_one w
          · exact hx.trans hpow
      _ = ρ ^ n := one_mul _
  have h₂ : ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q)) q‖ ≤ ρ ^ n := by
    rw [iteratedFDeriv_const_smul_apply' (hE₂.contDiffAt.of_le (by simp)), norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.c_pos]
    have hx := firstIntegration_phase_iteratedFDeriv_bound L₂ hL₂ n q
    have hpow : ‖L₂‖ ^ n ≤ ρ ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_left _ _)) _
    calc w.c * ‖iteratedFDeriv ℝ n (fun q => Complex.exp (L₂ q)) q‖ ≤ 1 * ρ ^ n := by
          gcongr
          · exact liquidWeight_c_le_one w
          · exact hx.trans hpow
      _ = ρ ^ n := one_mul _
  have hρn : 1 ≤ ρ ^ n := one_le_pow₀ hρ1
  have hfac : 1 ≤ (Nat.factorial n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  have hbc : ContDiff ℝ n ((fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) +
      (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q))) := hb.add hc
  rw [hsym, iteratedFDeriv_add_apply contDiff_const.contDiffAt hbc.contDiffAt,
    iteratedFDeriv_add_apply hb.contDiffAt hc.contDiffAt]
  calc _ ≤ ‖iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (w.a : ℂ)) q‖ +
        (‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (w.b : ℂ) • Complex.exp (L₁ q)) q‖ +
          ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (w.c : ℂ) • Complex.exp (L₂ q)) q‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ρ ^ n + (ρ ^ n + ρ ^ n) := by linarith
    _ = 3 * ρ ^ n * 1 := by ring
    _ ≤ 3 * ρ ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hfac
        positivity

/-! ### Compactness: uniform lower bounds for the determinant and the separation -/

/-- The first triangle angle as a function of the weight coordinates. -/
noncomputable def kasteleynCoordinateAngle₁ (v : Fin 3 → ℝ) : ℝ :=
  Real.arccos ((v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2) / (2 * v 0 * v 1))

/-- The second triangle angle as a function of the weight coordinates. -/
noncomputable def kasteleynCoordinateAngle₂ (v : Fin 3 → ℝ) : ℝ :=
  Real.arccos ((v 1 ^ 2 - v 0 ^ 2 - v 2 ^ 2) / (2 * v 0 * v 2))

theorem kasteleynCoordinateAngle₁_coordinates (w : LiquidHoneycombWeights) :
    kasteleynCoordinateAngle₁ (coefficientRgLiquidWeightCoordinates w) = liquidRootAngle₁ w := by
  simp [kasteleynCoordinateAngle₁, coefficientRgLiquidWeightCoordinates, liquidRootAngle₁]

theorem kasteleynCoordinateAngle₂_coordinates (w : LiquidHoneycombWeights) :
    kasteleynCoordinateAngle₂ (coefficientRgLiquidWeightCoordinates w) = liquidRootAngle₂ w := by
  simp [kasteleynCoordinateAngle₂, coefficientRgLiquidWeightCoordinates, liquidRootAngle₂]

theorem coordinates_pos_of_mem (W : CoefficientRgCompactLiquidWeightSet) {v : Fin 3 → ℝ}
    (hv : v ∈ coefficientRgLiquidWeightCoordinates '' W.weights) :
    0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 := by
  obtain ⟨w, -, rfl⟩ := hv
  simp [coefficientRgLiquidWeightCoordinates, w.a_pos, w.b_pos, w.c_pos]

theorem kasteleynCoordinateAngle₁_continuousOn (W : CoefficientRgCompactLiquidWeightSet) :
    ContinuousOn kasteleynCoordinateAngle₁ (coefficientRgLiquidWeightCoordinates '' W.weights) := by
  unfold kasteleynCoordinateAngle₁
  refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro v hv
  obtain ⟨h0, h1, -⟩ := coordinates_pos_of_mem W hv
  positivity

theorem kasteleynCoordinateAngle₂_continuousOn (W : CoefficientRgCompactLiquidWeightSet) :
    ContinuousOn kasteleynCoordinateAngle₂ (coefficientRgLiquidWeightCoordinates '' W.weights) := by
  unfold kasteleynCoordinateAngle₂
  refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro v hv
  obtain ⟨h0, -, h2⟩ := coordinates_pos_of_mem W hv
  positivity

theorem exists_pos_lower_bound_of_isCompact {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g K) (hpos : ∀ v ∈ K, 0 < g v) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ K, m ≤ g v := by
  rcases K.eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, one_pos, by simp [hempty]⟩
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hg
    exact ⟨g v₀, hpos v₀ hv₀, fun v hv => hmin hv⟩

/-- The plus root of the Kasteleyn chart in real coordinates. -/
private theorem kasteleynFamilyPoint_zero_coords (w : LiquidHoneycombWeights) :
    ((kasteleynFamilyPoint w 0).re, (kasteleynFamilyPoint w 0).im) = liquidRootPlus w := by
  simp [kasteleynFamilyPoint, physicalPlaneToComplex]

/-- The base determinant of the Kasteleyn chart is `±bc sin(θ₁ + θ₂)`. -/
theorem kasteleynFamily_base_det_abs (w : LiquidHoneycombWeights) :
    |(dressedChartCoordinateMatrix (bareGradientCoordinates (kasteleynBareDispersion w)
        (kasteleynFamilyPoint w 0))).det| =
      w.b * w.c * |Real.sin (liquidRootAngle₁ w + liquidRootAngle₂ w)| := by
  rw [kasteleynBareGradient_det, kasteleynFamilyPoint_zero_coords,
    kasteleynJacobianDeterminant_eq]
  simp only [liquidRootPlus]
  rw [show -liquidRootAngle₂ w - liquidRootAngle₁ w =
      -(liquidRootAngle₁ w + liquidRootAngle₂ w) by ring, Real.sin_neg, abs_mul, abs_mul,
    abs_neg, abs_of_pos w.b_pos, abs_of_pos w.c_pos]

/-- **Uniform lower bound for the base determinant** on a compact liquid weight set. -/
theorem kasteleynFamily_base_det_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ d : ℝ, 0 < d ∧ ∀ w ∈ W.weights,
      d ≤ |(dressedChartCoordinateMatrix (bareGradientCoordinates (kasteleynBareDispersion w)
        (kasteleynFamilyPoint w 0))).det| := by
  let g : (Fin 3 → ℝ) → ℝ := fun v =>
    v 1 * v 2 * |Real.sin (kasteleynCoordinateAngle₁ v + kasteleynCoordinateAngle₂ v)|
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' W.weights) := by
    have h1 := kasteleynCoordinateAngle₁_continuousOn W
    have h2 := kasteleynCoordinateAngle₂_continuousOn W
    exact ((continuous_apply 1).continuousOn.mul (continuous_apply 2).continuousOn).mul
      ((Real.continuous_sin.comp_continuousOn (h1.add h2)).abs)
  have hgw : ∀ w : LiquidHoneycombWeights, g (coefficientRgLiquidWeightCoordinates w) =
      |(dressedChartCoordinateMatrix (bareGradientCoordinates (kasteleynBareDispersion w)
        (kasteleynFamilyPoint w 0))).det| := by
    intro w
    rw [kasteleynFamily_base_det_abs]
    simp only [g, kasteleynCoordinateAngle₁_coordinates, kasteleynCoordinateAngle₂_coordinates]
    simp [coefficientRgLiquidWeightCoordinates]
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < g v := by
    rintro v ⟨w, -, rfl⟩
    rw [hgw]
    apply abs_pos.mpr
    rw [kasteleynBareGradient_det, kasteleynFamilyPoint_zero_coords]
    exact (kasteleynJacobianDeterminant_nonzero_at_root w _ (Or.inl rfl)).2
  obtain ⟨d, hd, hdK⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact hg hpos
  exact ⟨d, hd, fun w hw => (hdK _ ⟨w, hw, rfl⟩).trans_eq (hgw w)⟩

/-- The separation of the two Kasteleyn roots, with the explicit constant
`min(2θ₁, 2(π − θ₁))` (the proof of `kasteleynFamilyPoint_separation`). -/
theorem kasteleynFamilyPoint_separation_le (w : LiquidHoneycombWeights) (m n : ℤ) :
    min (2 * liquidRootAngle₁ w) (2 * (Real.pi - liquidRootAngle₁ w)) ≤
      momentumNorm (Complex.equivRealProd (kasteleynFamilyPoint w 0 - kasteleynFamilyPoint w 1) -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
  let θ := liquidRootAngle₁ w
  have hcoord : |2 * θ - 2 * Real.pi * (m : ℝ)| ≤ momentumNorm
      (Complex.equivRealProd (kasteleynFamilyPoint w 0 - kasteleynFamilyPoint w 1) -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
    apply le_trans _ (momentumProductNorm_le _)
    rw [Prod.norm_def]
    apply le_max_of_le_left
    simp [kasteleynFamilyPoint, physicalPlaneToComplex, liquidRootPlus,
      liquidRootMinus, Complex.equivRealProd, θ, two_mul, Real.norm_eq_abs]
  apply le_trans _ hcoord
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have ha := le_abs_self (2 * θ - 2 * Real.pi * (m : ℝ))
    have hh := min_le_left (2 * θ) (2 * (Real.pi - θ))
    nlinarith [Real.pi_pos]
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ha := neg_le_abs (2 * θ - 2 * Real.pi * (m : ℝ))
    have hh := min_le_right (2 * θ) (2 * (Real.pi - θ))
    nlinarith [Real.pi_pos]

/-- **Uniform separation of the two roots** on a compact liquid weight set. -/
theorem kasteleynFamilyPoint_separation_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ W.weights, ∀ m n : ℤ,
      δ ≤ momentumNorm (Complex.equivRealProd (kasteleynFamilyPoint w 0 - kasteleynFamilyPoint w 1) -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
  let g : (Fin 3 → ℝ) → ℝ := fun v =>
    min (2 * kasteleynCoordinateAngle₁ v) (2 * (Real.pi - kasteleynCoordinateAngle₁ v))
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' W.weights) := by
    have h1 := kasteleynCoordinateAngle₁_continuousOn W
    have h2 : ContinuousOn (fun v => 2 * kasteleynCoordinateAngle₁ v)
        (coefficientRgLiquidWeightCoordinates '' W.weights) := continuousOn_const.mul h1
    have h3 : ContinuousOn (fun v => 2 * (Real.pi - kasteleynCoordinateAngle₁ v))
        (coefficientRgLiquidWeightCoordinates '' W.weights) :=
      continuousOn_const.mul (continuousOn_const.sub h1)
    exact continuous_min.comp_continuousOn (h2.prodMk h3)
  have hgw : ∀ w : LiquidHoneycombWeights, g (coefficientRgLiquidWeightCoordinates w) =
      min (2 * liquidRootAngle₁ w) (2 * (Real.pi - liquidRootAngle₁ w)) := by
    intro w
    simp only [g, kasteleynCoordinateAngle₁_coordinates]
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < g v := by
    rintro v ⟨w, -, rfl⟩
    rw [hgw]
    have ht := (liquidRootAngles_mem_Ioo w).1
    exact lt_min (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact hg hpos
  refine ⟨δ, hδ, fun w hw m n => ?_⟩
  exact ((hδK _ ⟨w, hw, rfl⟩).trans_eq (hgw w)).trans (kasteleynFamilyPoint_separation_le w m n)

/-! ### Uniform witnesses and the uniform admissible scale -/

/-- **Uniform witnesses for the Kasteleyn source data** (§5.5.2 [`sec:finite-volume-sources`]). On a compact liquid weight set `W` there are constants `d, δ, A, ρ > 0` such
that every weight of `W` has a `DressedSourceWitness` whose chart, branch, point and separation
constants are the explicit functions of `(G, d, L, δ) = (1, d, 2, δ)` of
`dressedSourceWitness_of_bounds` and whose Gevrey constants are `A, ρ`. -/
theorem kasteleynDressedSourceWitness_uniform_with_fixedChartRadius (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ d δ A ρ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < A ∧ 0 < ρ ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        Wt.chart.scaleBound = dressedSourceWitnessScale 1 d 2 δ ∧
        Wt.chart.matrixBound = dressedSourceWitnessMatrixBound 1 d 2 ∧
        Wt.branchRadius = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.point.pointBound = dressedChartEstimateConstant (4 * 1 / d) 2 ∧
        Wt.point.scaleBound = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.separation = δ ∧ Wt.gevreyAmplitude = A ∧ Wt.gevreyRadius = ρ ∧
        Wt.chart.fixedChartRadius = δ / 4 := by
  obtain ⟨d, hd, hdW⟩ := kasteleynFamily_base_det_uniform W
  obtain ⟨δ, hδ, hδW⟩ := kasteleynFamilyPoint_separation_uniform W
  obtain ⟨A, ρ, hA, hρ, hGev⟩ := kasteleynSymbol_gevrey_uniform
  refine ⟨d, δ, A, ρ, hd, hδ, hA, hρ, fun w hw => ?_⟩
  have hfun : (fun k : ℝ × ℝ =>
      (kasteleynDressedDispersionSourceData w).chart.D.μ (physicalPlaneToComplex k)) =
      kasteleynSymbol w := by
    funext k
    exact kasteleynBareDispersion_plane w k
  apply dressedSourceWitness_of_bounds_with_fixedChartRadius (kasteleynDressedDispersionSourceData w)
    (kasteleynBareGradientCoordinates_norm_le w _) hd (hdW w hw) (by norm_num)
  · intro z
    change ‖fderiv ℝ (kasteleynBareDispersion w).μ z -
      fderiv ℝ (kasteleynBareDispersion w).μ (kasteleynFamilyPoint w 0)‖ ≤ _
    rw [kasteleynBareDispersion_fderiv, kasteleynBareDispersion_fderiv]
    exact kasteleynBareDifferential_sub_norm_le w _ _
  · exact hδ
  · exact hδW w hw
  · exact hA
  · exact hρ
  · intro n q
    rw [hfun]
    exact hGev w n q

/-- Compact-uniform witness constants for the Kasteleyn moving charts. -/
theorem kasteleynDressedSourceWitness_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ d δ A ρ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < A ∧ 0 < ρ ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        Wt.chart.scaleBound = dressedSourceWitnessScale 1 d 2 δ ∧
        Wt.chart.matrixBound = dressedSourceWitnessMatrixBound 1 d 2 ∧
        Wt.branchRadius = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.point.pointBound = dressedChartEstimateConstant (4 * 1 / d) 2 ∧
        Wt.point.scaleBound = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.separation = δ ∧ Wt.gevreyAmplitude = A ∧ Wt.gevreyRadius = ρ := by
  obtain ⟨d, δ, A, ρ, hd, hδ, hA, hρ, hW⟩ :=
    kasteleynDressedSourceWitness_uniform_with_fixedChartRadius W
  refine ⟨d, δ, A, ρ, hd, hδ, hA, hρ, fun w hw => ?_⟩
  obtain ⟨Wt, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ := hW w hw
  exact ⟨Wt, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- **The uniform admissible scale**. On a compact liquid weight set there is one `s > 0` such that `s₀ = b⋆ = s` is
admissible for the moving first-step family of every weight of the set. This is exactly what the
uniform matched-flow node requires of its constants `s₀, b⋆`
(`MatchedBulkFlowUniformStatement.forces_admissible`). -/
theorem kasteleynDressedSourceFastAdmissible_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ s : ℝ, 0 < s ∧ ∀ w ∈ W.weights,
      DressedSourceFastAdmissible (kasteleynDressedDispersionSourceData w) s s := by
  obtain ⟨d, δ, A, ρ, hd, hδ, -, -, hW⟩ := kasteleynDressedSourceWitness_uniform W
  have hN : (0 : ℝ) < 4 * 1 / d := by positivity
  have hL : (0 : ℝ) < 2 := by norm_num
  apply dressedSourceFastAdmissible_uniform_of_witnessBounds
    (fun w => kasteleynDressedDispersionSourceData w) W.weights
    (dressedSourceWitnessScale_pos one_pos hd hL hδ)
    (dressedSourceWitnessMatrixBound_pos one_pos hd hL)
    (dressedSourceWitnessMatrixBound_pos one_pos hd hL)
    (dressedChartEstimateScale_pos hN hL) (dressedChartEstimateConstant_pos hN hL)
    (dressedChartEstimateScale_pos hN hL) hδ
  intro w hw
  obtain ⟨Wt, h1, h2, h3, h4, h5, h6, -, -⟩ := hW w hw
  exact ⟨Wt, h1.ge, h2.le, h2.ge, h3.ge, h4.le, h5.ge, h6.ge⟩

/-! ### All five scale levels are uniform -/

/-- **The scales of the moving families depend on the witness only through its numeric
constants**: the fast, node and exact-zero scales of two witnessed data agree when their chart,
branch, point, separation and Gevrey constants agree. -/
theorem dressedSourceScales_congr {B₁ B₂ : DressedSourceWitnessedData}
    (h1 : B₁.witness.chart.scaleBound = B₂.witness.chart.scaleBound)
    (h2 : B₁.witness.chart.matrixBound = B₂.witness.chart.matrixBound)
    (h3 : B₁.witness.branchRadius = B₂.witness.branchRadius)
    (h4 : B₁.witness.point.pointBound = B₂.witness.point.pointBound)
    (h5 : B₁.witness.point.scaleBound = B₂.witness.point.scaleBound)
    (h6 : B₁.witness.separation = B₂.witness.separation)
    (h7 : B₁.witness.gevreyAmplitude = B₂.witness.gevreyAmplitude)
    (h8 : B₁.witness.gevreyRadius = B₂.witness.gevreyRadius) :
    dressedSourceFastScale B₁ = dressedSourceFastScale B₂ ∧
      dressedDispersionFamilyNodeScale B₁ = dressedDispersionFamilyNodeScale B₂ ∧
      dressedDispersionFamilyExactZeroScale B₁ = dressedDispersionFamilyExactZeroScale B₂ := by
  have hf : dressedSourceFastScale B₁ = dressedSourceFastScale B₂ := by
    simp only [dressedSourceFastScale, dressedDispersionSourceSmallScale,
      dressedSourceContinuityEpsilon, dressedSourceChartEpsilon, dressedSourceChartControl,
      dressedSourceBranchRadius, dressedSourcePointEstimate, dressedSourceBareZeroSeparation,
      h1, h2, h3, h4, h5, h6]
  have hc : dressedSourceBareCurvatureAmplitudeBound B₁ =
      dressedSourceBareCurvatureAmplitudeBound B₂ := by
    simp only [dressedSourceBareCurvatureAmplitudeBound, dressedSourceBareGevreyAmplitude,
      dressedSourceBareGevreyRadius, dressedSourceChartControl, h2, h7, h8]
  have hn : dressedDispersionFamilyNodeScale B₁ = dressedDispersionFamilyNodeScale B₂ := by
    simp only [dressedDispersionFamilyNodeScale, hf, hc, dressedSourceBareGevreyRadius,
      dressedSourceChartControl, h2, h8]
  refine ⟨hf, hn, ?_⟩
  simp only [dressedDispersionFamilyExactZeroScale, hn, hc, dressedSourceChartControl, h2]

/-- **Uniform scales at all levels** (§5.5.2 [`sec:finite-volume-sources`]). On a compact liquid
weight set there are common positive values of the fast, node and exact-zero scales: every weight
of the set has a witness at which these three scales take these values. In particular one pair
`s₀ = b⋆` below the three values is admissible at every level for every weight of the set. -/
theorem kasteleynDressedSourceScales_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ sf sn sz : ℝ, 0 < sf ∧ 0 < sn ∧ 0 < sz ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
        dressedSourceFastScale ⟨kasteleynDressedDispersionSourceData w, Wt⟩ = sf ∧
        dressedDispersionFamilyNodeScale ⟨kasteleynDressedDispersionSourceData w, Wt⟩ = sn ∧
        dressedDispersionFamilyExactZeroScale ⟨kasteleynDressedDispersionSourceData w, Wt⟩ = sz := by
  obtain ⟨d, δ, A, ρ, -, -, -, -, hW⟩ := kasteleynDressedSourceWitness_uniform W
  rcases W.weights.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, by simp [hempty]⟩
  obtain ⟨Wt₀, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hW w₀ hw₀
  let B₀ : DressedSourceWitnessedData := ⟨kasteleynDressedDispersionSourceData w₀, Wt₀⟩
  refine ⟨dressedSourceFastScale B₀, dressedDispersionFamilyNodeScale B₀,
    dressedDispersionFamilyExactZeroScale B₀, (dressedSourceFastScale_spec B₀).1,
    dressedDispersionFamilyNodeScale_pos B₀, dressedDispersionFamilyExactZeroScale_pos B₀,
    fun w hw => ?_⟩
  obtain ⟨Wt, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hW w hw
  refine ⟨Wt, dressedSourceScales_congr (B₁ := ⟨kasteleynDressedDispersionSourceData w, Wt⟩)
    (B₂ := B₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact b1.trans a1.symm
  · exact b2.trans a2.symm
  · exact b3.trans a3.symm
  · exact b4.trans a4.symm
  · exact b5.trans a5.symm
  · exact b6.trans a6.symm
  · exact b7.trans a7.symm
  · exact b8.trans a8.symm

end TiltedIsing.Impl.RG

/-!
## `kasteleynDressedSourceFastAdmissible_uniform` (PROVEN)

* Source: §5.5.2 [`sec:finite-volume-sources`] ("For the selected matched dispersion the constants below are uniform in `θ` and in the allowed torus shapes, with common bounds on the compact liquid weight set"), for the
  constants `s₀, b⋆` of `lem:dressed-dispersion-family` (Lemma 5.26 [`lem:dressed-dispersion-family`]) at the Kasteleyn symbol
  (§5.1 [`sec:fat-determinant`]).
* Lean: `∀ W : CoefficientRgCompactLiquidWeightSet, ∃ s > 0, ∀ w ∈ W.weights,
  DressedSourceFastAdmissible (kasteleynDressedDispersionSourceData w) s s`.
* Quantifiers: `W` first, then `s`, then the weights: `s` is uniform on `W`.
* Constants: `s` depends on `W` only through `d = min_W bc|sin(θ₁+θ₂)|` and
  `δ = min_W min(2θ₁, 2(π−θ₁))` (continuity on the compact coordinate image); `G = 1`, `L = 2` are
  uniform over all liquid weights.
* Premises: none beyond the compactness carried by `CoefficientRgCompactLiquidWeightSet`.

## `kasteleynDressedSourceWitness_uniform`, `kasteleynDressedSourceScales_uniform`
(PROVEN)

* Same source lines. The first gives, for every `w ∈ W`, a witness whose eight numeric constants
  (chart threshold, entry bound, branch radius, point constant and threshold, separation, Gevrey
  amplitude and radius) are the same numbers for all `w ∈ W`; the second gives common values of the
  fast, node and exact-zero scales, so that the smallness of `s₀, b⋆` at every level of the moving
  families is uniform on `W`.
-/

