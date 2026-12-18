-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements
import Mathlib.Tactic

/-!
# Uniform Gevrey jets of the absorbed shells

The scalar-absorbed shell of §5.4.2 [`sec:critical-flow`], in the fields normalized by
`Z_{j+1}`, is `(1+z) (χ_j - χ_{j+1}) / ((1 + z χ_j) L + E / Z)` with
`E = D_ω - L_ω`. In scale-one coordinates `q = s_j u` it becomes
`(1+z) f(u) / d(u)`, where `f` is the fixed adapted shell profile and
`d(u) = (1 + z χ(Au)) L(u) + μ Ẽ_j(u)`, `μ = s_j / Z`, with `Ẽ_j` the
normalized quadratic Taylor remainder `(D_ω - L_ω)(s_j u)/s_j²`.

The denominator is bounded below on the scale-one annulus in two regimes:
`Z` close to one (then `d = Z⁻¹ N_j + (1 + zχ - Z⁻¹) L`, with `N_j` the
normalized nonlinear dispersion) or `μ` small (then `d` is a small
perturbation of `(1 + zχ) L`). Along a small history with `Z_0 = 1` every
shell is in one of the two regimes. The factorial-square jets then follow
from the reciprocal and product lemmas of `lem:infrared-covariance`
(the proof of Lemma 5.18 [`lem:infrared-covariance`]), and `sourceRGShellBounds_of_rescaledJets` gives the
uniform shell bounds of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff Topology

/-! ### Linearity of the mixed partials -/

/-- The mixed partials are additive with a complex coefficient on
globally smooth functions. -/
theorem shellMultiPartial_add_const_mul {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℂ) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (fun y => f y + c * g y) (a, b) x =
      shellMultiPartial f (a, b) x + c * shellMultiPartial g (a, b) x := by
  have key : ∀ (v : ℝ × ℝ) (n : ℕ) (F G : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ G → infraredDirectionalJet v n (fun y => F y + c * G y) =
        fun y => infraredDirectionalJet v n F y + c * infraredDirectionalJet v n G y := by
    intro v n F G hF hG
    funext y
    have h := infraredDirectionalJet_sum v n (Finset.univ : Finset (Fin 2)) ![1, c] ![F, G]
      isOpen_univ (fun i _ => by
        fin_cases i
        · exact hF.contDiffOn
        · exact hG.contDiffOn) y (Set.mem_univ y)
    simpa [Fin.sum_univ_two] using h
  have hsmooth (v : ℝ × ℝ) (n : ℕ) {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
      ContDiff ℝ ∞ (infraredDirectionalJet v n F) :=
    contDiffOn_univ.mp (infraredDirectionalJet_contDiffOn v n isOpen_univ hF.contDiffOn)
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [key (0, 1) b f g hf hg, key (1, 0) a _ _ (hsmooth _ _ hf) (hsmooth _ _ hg)]

/-- A complex multiple scales every mixed partial. -/
theorem shellMultiPartial_const_mul {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (c : ℂ) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (fun y => c * g y) (a, b) x = c * shellMultiPartial g (a, b) x := by
  have h := shellMultiPartial_add_const_mul (f := fun _ => (0 : ℂ)) contDiff_const hg c a b x
  simp only [zero_add] at h
  rw [h]
  by_cases hab : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
  · rw [congrFun (shellMultiPartial_const a b 0 (by omega)) x, zero_add]

/-! ### The scale-one absorbed denominator -/

/-- The absorbed scale-one denominator `(1 + z χ(A u)) L(u) + μ Ẽ_j(u)`. -/
noncomputable def criticalRescaledRunningDenominator
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z μ : ℝ) (u : ℝ × ℝ) : ℂ :=
  (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) * linearDispersion D.shell w u +
    (μ : ℂ) * normalizedRescaledDispersionRemainder D.shell j w u

/-- The absorbed shell in scale-one coordinates. -/
noncomputable def criticalRescaledRunningShell
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z μ : ℝ) (u : ℝ × ℝ) : ℂ :=
  (1 + (z : ℂ)) * ((adaptedRescaledShellCutoff D j u : ℂ) *
    (criticalRescaledRunningDenominator D j w z μ u)⁻¹)

/-- The parameter `μ` of the scale-one denominator: zero for the reference
shell, `s_j / Z` for the full shell. -/
noncomputable def criticalRunningShellParameter
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z : ℝ) (reference : Bool) : ℝ :=
  if reference then 0 else infraredScale D.shell j / Z

theorem criticalChiProfile_contDiff (D : AdaptedInfraredCutoffData) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (D.shell.chi_gevreyTwo.1.comp D.A.toContinuousLinearMap.contDiff)

theorem criticalRescaledRunningDenominator_contDiff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (w : Fin 2) (z μ : ℝ) :
    ContDiff ℝ ∞ (criticalRescaledRunningDenominator D j w z μ) := by
  have hL : ContDiff ℝ ∞ (linearDispersion D.shell w) := (D.shell.differential w).contDiff
  exact ((contDiff_const.add (contDiff_const.mul (criticalChiProfile_contDiff D))).mul hL).add
    (contDiff_const.mul (normalizedRescaledDispersionRemainder_contDiff D.shell j w))

/-- The actual running multiplier of the recursion, rescaled to the unit
annulus, is the scale-one absorbed shell (§5.4.2 [`sec:critical-flow`]). -/
theorem jetWickAdaptedRunningMultiplier_rescaled (D : AdaptedInfraredCutoffData)
    (j : ℕ) (w : Fin 2) (z Z : ℝ) (reference : Bool) (u : ℝ × ℝ) :
    shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
        (1 + (z : ℂ)) reference) (infraredScale D.shell j) u =
      criticalRescaledRunningShell D j w z
        (criticalRunningShellParameter D j Z reference) u := by
  set s := infraredScale D.shell j with hs_def
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcut := adaptedInfraredShellCutoff_rescale D j u
  have hchi : adaptedInfraredCutoff D j (s • u) = D.shell.chi (D.A u) := by
    simp only [adaptedInfraredCutoff, ← hs_def, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hlin : linearDispersion D.shell w (s • u) = (s : ℂ) * linearDispersion D.shell w u := by
    simp only [linearDispersion, ContinuousLinearMap.map_smul, Complex.real_smul]
  have hrem : localDispersion D.shell w (s • u) - linearDispersion D.shell w (s • u) =
      (s : ℂ) ^ 2 * normalizedRescaledDispersionRemainder D.shell j w u := by
    simp only [normalizedRescaledDispersionRemainder, ← hs_def]
    field_simp
  set X := criticalRescaledRunningDenominator D j w z
    (criticalRunningShellParameter D j Z reference) u with hX
  have hden : (if reference then (1 + (z : ℂ) * (adaptedInfraredCutoff D j (s • u) : ℂ)) *
        linearDispersion D.shell w (s • u)
      else (1 + (z : ℂ) * (adaptedInfraredCutoff D j (s • u) : ℂ)) *
        linearDispersion D.shell w (s • u) +
        (localDispersion D.shell w (s • u) - linearDispersion D.shell w (s • u)) / (Z : ℂ)) =
      (s : ℂ) * X := by
    rw [hX, criticalRescaledRunningDenominator, criticalRunningShellParameter, hchi, hrem, hlin]
    cases reference
    · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_div]
      ring
    · simp only [ite_true, Complex.ofReal_zero, zero_mul, add_zero]
      ring
  unfold shellRescaledMultiplier jetWickAdaptedRunningMultiplier
  rw [hden, hcut, criticalRescaledRunningShell, div_eq_mul_inv, mul_inv]
  have hone : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsC
  linear_combination ((1 + (z : ℂ)) * (adaptedRescaledShellCutoff D j u : ℂ) * X⁻¹) * hone

/-! ### The lower bound in the two regimes -/

/-- The closed scale-one elliptic annulus. -/
def criticalRescaledAnnulus (D : AdaptedInfraredCutoffData) : Set (ℝ × ℝ) :=
  {u | 1 / 2 ≤ momentumNorm (D.A u) ∧ momentumNorm (D.A u) ≤ 2}

theorem criticalRescaledAnnulus_isClosed (D : AdaptedInfraredCutoffData) :
    IsClosed (criticalRescaledAnnulus D) := by
  have hc : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    unfold momentumNorm
    fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem criticalRescaledAnnulus_norm_le (D : AdaptedInfraredCutoffData) {u : ℝ × ℝ}
    (hu : u ∈ criticalRescaledAnnulus D) : ‖u‖ ≤ adaptedRescaledSupportRadius D := by
  have h1 : ‖u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A u) := by
    calc
      ‖u‖ = ‖D.A.symm (D.A u)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A u‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A u) := by
        gcongr
        exact momentumProductNorm_le _
  unfold adaptedRescaledSupportRadius
  calc
    ‖u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
      h1.trans (mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _))
    _ ≤ max ‖D.A.symm.toContinuousLinearMap‖ 1 * 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by norm_num)
    _ = 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by ring

/-- `N_j = L + s_j Ẽ_j`: the normalized dispersion is the linear part plus the
scaled quadratic remainder. -/
theorem adaptedNormalizedRescaledDispersion_eq_linear_add (D : AdaptedInfraredCutoffData)
    (j : ℕ) (w : Fin 2) (u : ℝ × ℝ) :
    adaptedNormalizedRescaledDispersion D j w u = linearDispersion D.shell w u +
      (infraredScale D.shell j : ℂ) * normalizedRescaledDispersionRemainder D.shell j w u := by
  set s := infraredScale D.shell j with hs_def
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hlin : linearDispersion D.shell w (s • u) = (s : ℂ) * linearDispersion D.shell w u := by
    simp only [linearDispersion, ContinuousLinearMap.map_smul, Complex.real_smul]
  simp only [adaptedNormalizedRescaledDispersion, normalizedRescaledDispersionRemainder, ← hs_def,
    hlin]
  field_simp
  ring

/-- The two regimes of the absorbed denominator: a small parameter `μ`, or
`μ = s_j / Z` with `Z` close to one. -/
def CriticalRunningRegime (D : AdaptedInfraredCutoffData) (j : ℕ) (ε₀ t₀ μ : ℝ) : Prop :=
  (0 ≤ μ ∧ μ ≤ t₀) ∨ ∃ Z : ℝ, |Z - 1| ≤ ε₀ ∧ μ = infraredScale D.shell j / Z

theorem norm_one_add_ge {x : ℂ} : 1 - ‖x‖ ≤ ‖1 + x‖ := by
  have h := norm_sub_le (1 + x) x
  rw [add_sub_cancel_right, norm_one] at h
  linarith

/-- On the scale-one annulus the absorbed denominator is bounded below,
uniformly in the scale, in both regimes. -/
theorem criticalRescaledRunningDenominator_lower (D : AdaptedInfraredCutoffData) :
    ∃ ε₀ t₀ δ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < δ ∧
      ∀ (j : ℕ) (w : Fin 2) (z μ : ℝ), |z| ≤ ε₀ → CriticalRunningRegime D j ε₀ t₀ μ →
        ∀ u ∈ criticalRescaledAnnulus D,
          δ ≤ ‖criticalRescaledRunningDenominator D j w z μ u‖ := by
  obtain ⟨_, Cχ, Rχ, hCχ, hRχ, hχb⟩ := D.shell.chi_gevreyTwo
  have hχ (x : ℝ × ℝ) : |D.shell.chi x| ≤ Cχ := by
    have h := hχb 0 x
    simpa [norm_iteratedFDeriv_zero] using h
  let r := adaptedRescaledSupportRadius D
  have hr : 0 ≤ r := (adaptedRescaledSupportRadius_pos D).le
  obtain ⟨AE, BE, hAE, hBE, hE⟩ :=
    normalizedRescaledDispersionRemainder_uniform_derivatives_on_ball D.shell r hr
  have hE0 (j : ℕ) (w : Fin 2) (u : ℝ × ℝ) (hu : ‖u‖ ≤ r) :
      ‖normalizedRescaledDispersionRemainder D.shell j w u‖ ≤ AE := by
    have h := hE j w u hu 0
    simpa [norm_iteratedFDeriv_zero] using h
  obtain ⟨δN, hδN, hN⟩ := adaptedNormalizedDispersion_uniform_lower D
  let ε₀ := min (1 / 2) (min (1 / (2 * (Cχ + 1))) (δN / (6 * (Cχ + 2))))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀h : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀χ : ε₀ * Cχ ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (2 * (Cχ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      ε₀ * Cχ ≤ 1 / (2 * (Cχ + 1)) * Cχ := mul_le_mul_of_nonneg_right h1 hCχ.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
  have hε₀N : 6 * (Cχ + 2) * ε₀ ≤ δN := by
    have h1 : ε₀ ≤ δN / (6 * (Cχ + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let t₀ := 1 / (8 * AE)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀E : t₀ * AE = 1 / 8 := by dsimp [t₀]; field_simp
  refine ⟨ε₀, t₀, min (1 / 8) (δN / 3), hε₀, hε₀h, ht₀, by positivity, ?_⟩
  intro j w z μ hz hreg u hu
  have hur : ‖u‖ ≤ r := criticalRescaledAnnulus_norm_le D hu
  set χu : ℂ := (D.shell.chi (D.A u) : ℂ)
  set L := linearDispersion D.shell w u
  set E := normalizedRescaledDispersionRemainder D.shell j w u
  have hL : ‖L‖ = momentumNorm (D.A u) := adaptedLinearDispersion_norm D w u
  have hzχ : ‖(z : ℂ) * χu‖ ≤ ε₀ * Cχ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz (hχ _) (abs_nonneg _) hε₀.le
  have ha : 1 / 2 ≤ ‖1 + (z : ℂ) * χu‖ := by
    have := norm_one_add_ge (x := (z : ℂ) * χu)
    linarith
  have hEu : ‖E‖ ≤ AE := hE0 j w u hur
  rcases hreg with ⟨hμ0, hμt⟩ | ⟨Z, hZ, hμ⟩
  · -- small `μ`
    have hmain : 1 / 8 ≤ ‖criticalRescaledRunningDenominator D j w z μ u‖ := by
      have htri := norm_sub_le (criticalRescaledRunningDenominator D j w z μ u) ((μ : ℂ) * E)
      have hsub : criticalRescaledRunningDenominator D j w z μ u - (μ : ℂ) * E =
          (1 + (z : ℂ) * χu) * L := by
        simp only [criticalRescaledRunningDenominator, χu, L, E]; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at htri
      have hprod : 1 / 4 ≤ ‖1 + (z : ℂ) * χu‖ * ‖L‖ := by
        rw [hL]
        calc
          (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
          _ ≤ ‖1 + (z : ℂ) * χu‖ * momentumNorm (D.A u) :=
            mul_le_mul ha hu.1 (by norm_num) (norm_nonneg _)
      have hμE : μ * ‖E‖ ≤ 1 / 8 := by
        calc
          μ * ‖E‖ ≤ t₀ * AE := mul_le_mul hμt hEu (norm_nonneg _) ht₀.le
          _ = 1 / 8 := ht₀E
      linarith
    exact (min_le_left _ _).trans hmain
  · -- `Z` close to one
    have hZlo : 1 / 2 ≤ Z := by
      have := (abs_le.mp hZ).1
      linarith
    have hZhi : Z ≤ 3 / 2 := by
      have := (abs_le.mp hZ).2
      linarith
    have hZpos : 0 < Z := by linarith
    have hZC : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
    set N := adaptedNormalizedRescaledDispersion D j w u
    have hNid := adaptedNormalizedRescaledDispersion_eq_linear_add D j w u
    have hd : criticalRescaledRunningDenominator D j w z μ u =
        (Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L := by
      rw [show N = L + (infraredScale D.shell j : ℂ) * E from hNid]
      simp only [criticalRescaledRunningDenominator, hμ, Complex.ofReal_div, χu, L, E]
      field_simp
      ring
    have hNlow : δN ≤ ‖N‖ := hN j w u hu.1 hu.2
    have hZinv : 2 / 3 ≤ Z⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hZpos]
      linarith
    have hone : ‖(1 : ℂ) - (Z : ℂ)⁻¹‖ ≤ 2 * ε₀ := by
      have heq : (1 : ℂ) - (Z : ℂ)⁻¹ = (((Z - 1) / Z : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hZpos,
        div_le_iff₀ hZpos]
      nlinarith [abs_nonneg (Z - 1)]
    have hcoef : ‖(1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu‖ ≤ ε₀ * (Cχ + 2) := by
      calc
        ‖(1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu‖ ≤ ‖(1 : ℂ) - (Z : ℂ)⁻¹‖ + ‖(z : ℂ) * χu‖ :=
          norm_add_le _ _
        _ ≤ 2 * ε₀ + ε₀ * Cχ := add_le_add hone hzχ
        _ = ε₀ * (Cχ + 2) := by ring
    have hfirst : 2 / 3 * δN ≤ ‖(Z : ℂ)⁻¹ * N‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
      exact mul_le_mul hZinv hNlow hδN.le (by positivity)
    have hsecond : ‖((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L‖ ≤ ε₀ * (Cχ + 2) * 2 := by
      rw [norm_mul, hL]
      exact mul_le_mul hcoef hu.2 (momentumNorm_nonneg _) (by positivity)
    have htri := norm_sub_le ((Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L)
      (((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L)
    rw [add_sub_cancel_right] at htri
    rw [hd]
    have : δN / 3 ≤ ‖(Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L‖ := by
      nlinarith
    exact (min_le_right _ _).trans this

/-! ### Uniform jets of the scale-one absorbed denominator -/

theorem adaptedRemainderBallJets_mono {f : ℝ × ℝ → ℂ} {A A' B B' R : ℝ}
    (h : AdaptedRemainderBallJets f A B R) (hA : A ≤ A') (hB0 : 0 ≤ B) (hB : B ≤ B') :
    AdaptedRemainderBallJets f A' B' R := by
  intro q hq a b
  refine (h q hq a b).trans ?_
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) ((h q hq 0 0).trans (by simp))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul hA (pow_le_pow_left₀ hB0 hB _) (pow_nonneg hB0 _) (hA0.trans hA)

/-- Ball jets of the absorbed denominator, uniformly in the scale, the flavor,
`|z| ≤ 1` and `|μ| ≤ Mμ`. -/
theorem criticalRescaledRunningDenominator_ballJets (D : AdaptedInfraredCutoffData)
    (Mμ : ℝ) (hMμ : 0 ≤ Mμ) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ (j : ℕ) (w : Fin 2) (z μ : ℝ), |z| ≤ 1 → |μ| ≤ Mμ →
      AdaptedRemainderBallJets (criticalRescaledRunningDenominator D j w z μ) K B
        (adaptedRescaledSupportRadius D) := by
  let r := adaptedRescaledSupportRadius D
  have hr : 0 ≤ r := (adaptedRescaledSupportRadius_pos D).le
  have hχc : IsGevreyTwo (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) :=
    isGevreyTwo_comp_continuousLinearMap (fun y => (D.shell.chi y : ℂ))
      (isGevreyTwo_ofReal D.shell.chi_gevreyTwo) D.A.toContinuousLinearMap
  obtain ⟨hχs, Cc, Rc, hCc, hRc, hc⟩ := hχc
  let Rc' := max Rc 1
  have hRc' : 1 ≤ Rc' := le_max_right _ _
  -- the cutoff factor `1 + z χ(Au)`
  have hajets (z : ℝ) (hz : |z| ≤ 1) :
      AdaptedRemainderBallJets (fun u => 1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ))
        (1 + Cc) Rc' r := by
    intro q _ a b
    rw [shellMultiPartial_add_const_mul contDiff_const hχs (z : ℂ) a b q]
    have hder : ‖shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) (a, b) q‖ ≤
        Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
      (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχs.contDiffOn q
        (Set.mem_univ q) a b).trans ((hc (a + b) q).trans (by
          gcongr; exact le_max_left _ _))
    have hzder : ‖(z : ℂ) * shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ))
        (a, b) q‖ ≤ Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 1 * (Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
          mul_le_mul hz hder (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hpow : 1 ≤ Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      have h1 : 1 ≤ Rc' ^ (a + b) := one_le_pow₀ hRc'
      have h2 : (1 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        nlinarith
      nlinarith
    by_cases hab : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      have h0 : shellMultiPartial (fun _ : ℝ × ℝ => (1 : ℂ)) (0, 0) q = 1 := by
        simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
      rw [h0]
      calc
        ‖1 + (z : ℂ) * shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) (0, 0) q‖
            ≤ 1 + Cc * Rc' ^ (0 + 0) * (Nat.factorial (0 + 0) : ℝ) ^ 2 :=
          (norm_add_le _ _).trans (by rw [norm_one]; linarith)
        _ = (1 + Cc) * Rc' ^ (0 + 0) * (Nat.factorial (0 + 0) : ℝ) ^ 2 := by simp
    · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, zero_add]
      refine hzder.trans ?_
      have : Cc * (Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ≤
          (1 + Cc) * (Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  -- the linear dispersion
  let KL := (r + 1) * (‖D.shell.differential 0‖ + ‖D.shell.differential 1‖) + 1
  have hLjets (w : Fin 2) : AdaptedRemainderBallJets (linearDispersion D.shell w) KL 1 r := by
    have h := adaptedRemainderLinearCoordinate_ballJets (D.shell.differential w) hr
    refine adaptedRemainderBallJets_mono h ?_ zero_le_one le_rfl
    have hw : ‖D.shell.differential w‖ ≤
        ‖D.shell.differential 0‖ + ‖D.shell.differential 1‖ := by
      fin_cases w
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    dsimp [KL]
    gcongr
  -- the quadratic remainder
  obtain ⟨AE, BE, hAE, hBE, hE⟩ :=
    normalizedRescaledDispersionRemainder_uniform_derivatives_on_ball D.shell r hr
  have hEjets (j : ℕ) (w : Fin 2) :
      AdaptedRemainderBallJets (normalizedRescaledDispersionRemainder D.shell j w) AE BE r := by
    intro q hq a b
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      (normalizedRescaledDispersionRemainder_contDiff D.shell j w).contDiffOn q
        (Set.mem_univ q) a b).trans (hE j w q hq (a + b))
  let KP := (1 + Cc) * KL
  let BP := 2 * (Rc' + 1)
  let B := max BP BE
  refine ⟨KP + Mμ * AE, B, by positivity, lt_of_lt_of_le hBE (le_max_right _ _), ?_⟩
  intro j w z μ hz hμ
  have hLs : ContDiff ℝ ∞ (linearDispersion D.shell w) := (D.shell.differential w).contDiff
  have has : ContDiff ℝ ∞ (fun u => 1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) :=
    contDiff_const.add (contDiff_const.mul hχs)
  have hP := adaptedRemainderBallJets_mul has hLs (by positivity) (by positivity)
    (by positivity) zero_lt_one (hajets z hz) (hLjets w)
  have hPs : ContDiff ℝ ∞ (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
      linearDispersion D.shell w u) := has.mul hLs
  intro q hq a b
  have hEs := normalizedRescaledDispersionRemainder_contDiff D.shell j w
  change ‖shellMultiPartial (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
      linearDispersion D.shell w u + (μ : ℂ) * normalizedRescaledDispersionRemainder D.shell j w u)
      (a, b) q‖ ≤ _
  rw [shellMultiPartial_add_const_mul hPs hEs (μ : ℂ) a b q]
  have h1 := hP q hq a b
  have h2 := hEjets j w q hq a b
  have hBP : BP ^ (a + b) ≤ B ^ (a + b) :=
    pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have hBE' : BE ^ (a + b) ≤ B ^ (a + b) :=
    pow_le_pow_left₀ hBE.le (le_max_right _ _) _
  have hfac : (0 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) ^ 2 := by positivity
  calc
    _ ≤ ‖shellMultiPartial (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
          linearDispersion D.shell w u) (a, b) q‖ +
        ‖(μ : ℂ)‖ * ‖shellMultiPartial (normalizedRescaledDispersionRemainder D.shell j w)
          (a, b) q‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ KP * BP ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
        Mμ * (AE * BE ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add h1 (mul_le_mul hμ h2 (norm_nonneg _) hMμ)
    _ ≤ KP * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
        Mμ * (AE * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
      gcongr
    _ = (KP + Mμ * AE) * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by ring

/-! ### Jets of the scale-one absorbed shell -/

/-- **Uniform Gevrey-2 jets of the absorbed shell** in scale-one
coordinates, uniformly in the scale, the flavor, `|z| ≤ ε₀`, and `μ` in
either regime (§5.4.2 [`sec:critical-flow`]; the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem criticalRescaledRunningShell_jets (D : AdaptedInfraredCutoffData) :
    ∃ ε₀ t₀ A B : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < A ∧ 0 < B ∧
      ∀ (j : ℕ) (w : Fin 2) (z μ : ℝ), |z| ≤ ε₀ → CriticalRunningRegime D j ε₀ t₀ μ →
        ContDiff ℝ ∞ (criticalRescaledRunningShell D j w z μ) ∧
        ∀ (u : ℝ × ℝ) (a b : ℕ),
          ‖shellMultiPartial (criticalRescaledRunningShell D j w z μ) (a, b) u‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨ε₀, t₀, δ, hε₀, hε₀h, ht₀, hδ, hlow⟩ := criticalRescaledRunningDenominator_lower D
  let Mμ := t₀ + 2 * D.shell.dStar.1
  have hMμ : 0 ≤ Mμ := add_nonneg ht₀.le (by linarith [D.shell.dStar.property])
  obtain ⟨K, Bd, hK, hBd, hdjets⟩ := criticalRescaledRunningDenominator_ballJets D Mμ hMμ
  obtain ⟨hcutSmooth, Ccut, Rcut, hCcut, hRcut, hcutjet⟩ :=
    adaptedRescaledShellCutoff_isGevreyTwo D 0
  let Rinv := 4 * Bd * (1 + δ⁻¹ * K)
  let S := max Rcut Rinv
  have hS : 0 < S := lt_of_lt_of_le hRcut (le_max_left _ _)
  refine ⟨ε₀, t₀, (3 / 2 * Ccut) * δ⁻¹, 2 * S, hε₀, hε₀h, ht₀, by positivity, by positivity, ?_⟩
  intro j w z μ hz hreg
  have hz1 : |z| ≤ 1 := hz.trans (hε₀h.trans (by norm_num))
  have hμ : |μ| ≤ Mμ := by
    rcases hreg with ⟨h0, ht⟩ | ⟨Z, hZ, hμZ⟩
    · rw [abs_of_nonneg h0]; dsimp [Mμ]; linarith [D.shell.dStar.property]
    · have hZlo : 1 / 2 ≤ Z := by linarith [(abs_le.mp hZ).1]
      have hZpos : 0 < Z := by linarith
      have hs0 : 0 ≤ infraredScale D.shell j :=
        (div_pos D.shell.dStar.property (by positivity)).le
      rw [hμZ, abs_of_nonneg (div_nonneg hs0 hZpos.le), div_le_iff₀ hZpos]
      have hsle := infraredScale_le_dStar D.shell j
      dsimp [Mμ]
      nlinarith
  let d := criticalRescaledRunningDenominator D j w z μ
  have hd : ContDiff ℝ ∞ d := criticalRescaledRunningDenominator_contDiff D j w z μ
  let f : ℝ × ℝ → ℂ := fun u => (1 + (z : ℂ)) * (adaptedRescaledShellCutoff D j u : ℂ)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hcutSmooth
  have hF : criticalRescaledRunningShell D j w z μ = fun u => f u * (d u)⁻¹ := by
    funext u
    simp only [criticalRescaledRunningShell, f, d]
    ring
  let U := {x | d x ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  let V := (criticalRescaledAnnulus D)ᶜ
  have hV : IsOpen V := (criticalRescaledAnnulus_isClosed D).isOpen_compl
  have hmemU (u : ℝ × ℝ) (hu : u ∈ criticalRescaledAnnulus D) : u ∈ U := by
    change d u ≠ 0
    exact norm_pos_iff.mp (hδ.trans_le (hlow j w z μ hz hreg u hu))
  have hcut0 (u : ℝ × ℝ) (hu : u ∈ V) : adaptedRescaledShellCutoff D j u = 0 := by
    by_contra hne
    exact hu (adaptedRescaledShellCutoff_window D j u hne)
  have hzero : ∀ u ∈ V, criticalRescaledRunningShell D j w z μ u = 0 := by
    intro u hu
    simp [criticalRescaledRunningShell, hcut0 u hu]
  have h3 : ‖(1 + (z : ℂ))‖ ≤ 3 / 2 := by
    calc
      ‖(1 + (z : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by
        rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
        linarith
      _ = 3 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · have hOnU : ContDiffOn ℝ ∞ (criticalRescaledRunningShell D j w z μ) U := by
      rw [hF]
      exact hf.contDiffOn.mul (hd.contDiffOn.inv (fun _ hx => hx))
    have hOnV : ContDiffOn ℝ ∞ (criticalRescaledRunningShell D j w z μ) V :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr hzero
    have hcover : U ∪ V = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hu : u ∈ criticalRescaledAnnulus D
      · exact Or.inl (hmemU u hu)
      · exact Or.inr hu
    exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hU hV
  intro u a b
  by_cases hu : u ∈ criticalRescaledAnnulus D
  · have huU := hmemU u hu
    have hur := criticalRescaledAnnulus_norm_le D hu
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hd.contDiffOn (fun _ hx => hx) u huU
      δ K Bd hδ hK hBd (hlow j w z μ hz hreg u hu) (fun a b => hdjets j w z μ hz1 hμ u hur a b)
    rw [hF]
    apply shellMultiPartial_mul_gevreyTwo_bound hU hf.contDiffOn
      (hd.contDiffOn.inv (fun _ hx => hx)) u huU (3 / 2 * Ccut) δ⁻¹ S (by positivity)
      (by positivity) hS.le
    · intro a' b'
      have hcm := shellMultiPartial_const_mul hcutSmooth (1 + (z : ℂ)) a' b' u
      change ‖shellMultiPartial (fun y => (1 + (z : ℂ)) *
        (adaptedRescaledShellCutoff D 0 y : ℂ)) (a', b') u‖ ≤ _
      rw [hcm, norm_mul]
      have hc := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcutSmooth.contDiffOn u
        (Set.mem_univ u) a' b').trans (hcutjet (a' + b') u)
      have hRS : Rcut ^ (a' + b') ≤ S ^ (a' + b') :=
        pow_le_pow_left₀ hRcut.le (le_max_left _ _) _
      calc
        _ ≤ 3 / 2 * (Ccut * Rcut ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2) :=
          mul_le_mul h3 hc (norm_nonneg _) (by norm_num)
        _ ≤ 3 / 2 * (Ccut * S ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    · intro a' b'
      refine (hinv a' b').trans ?_
      gcongr
      exact le_max_right _ _
  · have hnear : criticalRescaledRunningShell D j w z μ =ᶠ[𝓝 u]
        (fun _ : ℝ × ℝ => (0 : ℂ)) := by
      filter_upwards [hV.mem_nhds hu] with y hy
      exact hzero y hy
    have hz0 : shellMultiPartial (criticalRescaledRunningShell D j w z μ) (a, b) u = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hz0, norm_zero]
    positivity

/-! ### Shell bounds for the actual running multipliers -/

/-- The unscaled running multiplier is the dilation of its scale-one form. -/
theorem jetWickAdaptedRunningMultiplier_eq_dilation (D : AdaptedInfraredCutoffData)
    (j : ℕ) (w : Fin 2) (z Z : ℝ) (reference : Bool) :
    jetWickAdaptedRunningMultiplier D j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
        (1 + (z : ℂ)) reference =
      fun q => (infraredScale D.shell j : ℂ)⁻¹ * criticalRescaledRunningShell D j w z
        (criticalRunningShellParameter D j Z reference) ((infraredScale D.shell j)⁻¹ • q) := by
  funext q
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hsC : (infraredScale D.shell j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [← jetWickAdaptedRunningMultiplier_rescaled D j w z Z reference, shellRescaledMultiplier,
    smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  field_simp

/-- **Uniform shell bounds for the running multipliers** (Theorem 5.17 [`thm:conditional-renormalized-trees`]
with §5.4.2 [`sec:critical-flow`]): there are `ε₀, t₀` and shell constants
`κ, c₁, cΓ` such that, at every scale, the running multiplier with scalar
jet `|z| ≤ ε₀` and normalization `Z` with `|Z - 1| ≤ ε₀` or
`s_j ≤ t₀ Z` (always for the reference shell) satisfies `SourceRGShellBounds`. -/
theorem criticalRunningShell_sourceRGShellBounds (D : AdaptedInfraredCutoffData) :
    ∃ ε₀ t₀ κ c₁ cΓ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (z Z : ℝ) (reference : Bool), |z| ≤ ε₀ →
        (reference = true ∨ |Z - 1| ≤ ε₀ ∨ (0 < Z ∧ infraredScale D.shell j ≤ t₀ * Z)) →
        SourceRGShellBounds D j κ c₁ cΓ (fun w => jetWickAdaptedRunningMultiplier D j w
          (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
          (1 + (z : ℂ)) reference) := by
  obtain ⟨ε₀, t₀, A, B, hε₀, hε₀h, ht₀, hA, hB, hjets⟩ := criticalRescaledRunningShell_jets D
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hbounds⟩ := sourceRGShellBounds_of_rescaledJets D A B hA hB
  refine ⟨ε₀, t₀, κ, c₁, cΓ, hε₀, hε₀h, ht₀, hκ, hc₁, hcΓ, ?_⟩
  intro j z Z reference hz hregime
  set s := infraredScale D.shell j with hs_def
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hreg : CriticalRunningRegime D j ε₀ t₀ (criticalRunningShellParameter D j Z reference) := by
    cases reference
    · simp only [criticalRunningShellParameter, Bool.false_eq_true, ite_false]
      rcases hregime with h | h | ⟨hZ, hsZ⟩
      · exact absurd h (by simp)
      · exact Or.inr ⟨Z, h, rfl⟩
      · exact Or.inl ⟨div_nonneg hs.le hZ.le, (div_le_iff₀ hZ).mpr (by linarith)⟩
    · simp only [criticalRunningShellParameter, ite_true]
      exact Or.inl ⟨le_rfl, ht₀.le⟩
  apply hbounds j
  · intro w
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    have hsm := (hjets j w z _ hz hreg).1
    exact contDiff_const.mul (hsm.comp (contDiff_id.const_smul _))
  · intro w
    exact jetWickAdaptedRunningMultiplier_support D j w _ _ _ reference
  · intro w q a b
    have heq : shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
        (1 + (z : ℂ)) reference) s =
        criticalRescaledRunningShell D j w z (criticalRunningShellParameter D j Z reference) := by
      funext u
      exact jetWickAdaptedRunningMultiplier_rescaled D j w z Z reference u
    rw [heq]
    exact (hjets j w z _ hz hreg).2 q a b

/-! ### Small histories with `Z_0 = 1` -/

/-- Cumulative bounds for a normalization history with small ratios. -/
theorem criticalNormalization_cumulative_bounds {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₁q : ε₁ ≤ 1 / 4)
    (z Z : ℕ → ℝ) (hZ0 : Z 0 = 1) (hstep : ∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) :
    ∀ j, (∀ k ≤ j, |z k| ≤ ε₁) →
      (3 / 4 : ℝ) ^ j ≤ Z j ∧ |Z j - 1| ≤ (1 + ε₁) ^ j - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [hZ0]
  | succ j ih =>
    intro hz
    obtain ⟨hlo, hdev⟩ := ih (fun k hk => hz k (by omega))
    have hzj : |z (j + 1)| ≤ ε₁ := hz (j + 1) le_rfl
    have hzl : -ε₁ ≤ z (j + 1) := (abs_le.mp hzj).1
    have hpos : 0 ≤ (3 / 4 : ℝ) ^ j := by positivity
    have hZpos : 0 ≤ Z j := hpos.trans hlo
    have hZabs : |Z j| ≤ (1 + ε₁) ^ j := by
      rw [abs_of_nonneg hZpos]
      have := (abs_le.mp hdev).2
      linarith
    rw [hstep j]
    constructor
    · rw [pow_succ]
      have h34 : 3 / 4 ≤ 1 + z (j + 1) := by linarith
      exact mul_le_mul hlo h34 (by norm_num) hZpos
    · have heq : Z j * (1 + z (j + 1)) - 1 = (Z j - 1) + Z j * z (j + 1) := by ring
      rw [heq, pow_succ]
      calc
        |(Z j - 1) + Z j * z (j + 1)| ≤ |Z j - 1| + |Z j| * |z (j + 1)| := by
          rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ((1 + ε₁) ^ j - 1) + (1 + ε₁) ^ j * ε₁ :=
          add_le_add hdev (mul_le_mul hZabs hzj (abs_nonneg _) (by positivity))
        _ = (1 + ε₁) ^ j * (1 + ε₁) - 1 := by ring

/-- **The two regimes along a small history.** For a normalization history
with `Z_0 = 1` and ratios `1 + z_k` with `|z_k| ≤ ε₁`, every `Z_j` is
positive and either `|Z_j - 1| ≤ ε₀` or `s₀ 2^{-(j+1)} ≤ t₀ Z_j`. -/
theorem criticalNormalization_regime {s₀ t₀ ε₀ : ℝ} (hs₀ : 0 < s₀) (ht₀ : 0 < t₀)
    (hε₀ : 0 < ε₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧
      ∀ (z Z : ℕ → ℝ), Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ j, (∀ k ≤ j, |z k| ≤ ε₁) →
          0 < Z j ∧ (|Z j - 1| ≤ ε₀ ∨ s₀ / 2 ^ (j + 1) ≤ t₀ * Z j) := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos ht₀ hs₀) (by norm_num : (2 / 3 : ℝ) < 1)
  have hcont : ContinuousAt (fun x : ℝ => (1 + x) ^ J) 0 :=
    ((continuous_const.add continuous_id).pow J).continuousAt
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hcont ε₀ hε₀
  refine ⟨min (η / 2) (1 / 4), by positivity, min_le_right _ _, ?_⟩
  intro z Z hZ0 hstep j hz
  set ε₁ := min (η / 2) (1 / 4) with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  obtain ⟨hlo, hdev⟩ := criticalNormalization_cumulative_bounds hε₁0 (min_le_right _ _) z Z hZ0
    hstep j hz
  have hZpos : 0 < Z j := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hZpos, ?_⟩
  by_cases hjJ : j ≤ J
  · left
    have hmono : (1 + ε₁) ^ j ≤ (1 + ε₁) ^ J := pow_le_pow_right₀ (by linarith) hjJ
    have hclose : |(1 + ε₁) ^ J - 1| < ε₀ := by
      have h := hηc (x := ε₁) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hε₁0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      simpa [Real.dist_eq] using h
    have := (abs_lt.mp hclose).2
    linarith
  · right
    have hJj : J ≤ j := by omega
    have hpow : (2 / 3 : ℝ) ^ j ≤ (2 / 3) ^ J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hJj
    have hhalf : s₀ / 2 ^ (j + 1) ≤ s₀ * ((2 / 3 : ℝ) ^ j * (3 / 4) ^ j) := by
      rw [← mul_pow, show (2 / 3 : ℝ) * (3 / 4) = 1 / 2 by norm_num, div_pow, one_pow,
        div_le_iff₀ (by positivity), pow_succ]
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      field_simp
      nlinarith
    have hlt : s₀ * (2 / 3 : ℝ) ^ J < t₀ := by
      rwa [lt_div_iff₀ hs₀, mul_comm] at hJ
    calc
      s₀ / 2 ^ (j + 1) ≤ s₀ * ((2 / 3 : ℝ) ^ j * (3 / 4) ^ j) := hhalf
      _ ≤ s₀ * ((2 / 3 : ℝ) ^ J * (3 / 4) ^ j) := by gcongr
      _ = (s₀ * (2 / 3 : ℝ) ^ J) * (3 / 4) ^ j := by ring
      _ ≤ t₀ * (3 / 4) ^ j := mul_le_mul_of_nonneg_right hlt.le (by positivity)
      _ ≤ t₀ * Z j := mul_le_mul_of_nonneg_left hlo ht₀.le

/-! ### The actual shells of the critical flow -/

/-- **Shell bounds for the critical-flow shells along every small history**
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). In the outer chart, whose shell
annulus at step `k` is the annulus integrated by the recursion at step
`k` (`criticalCausalShells_eq_outer`), every shell of
`criticalCausalShells (criticalHalfCutoff outer) …` satisfies
`SourceRGShellBounds outer k κ c₁ cΓ` with constants depending only on the
chart, as long as the scalar jets up to that step are at most `ε₁`. -/
theorem criticalCausalShells_sourceRGShellBounds (outer : AdaptedInfraredCutoffData) :
    ∃ ε₁ κ c₁ cΓ : ℝ, 0 < ε₁ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ (reference : Bool) (j : ℕ), (∀ k ≤ j, |z k| ≤ ε₁) →
        ∀ k ≤ j, SourceRGShellBounds outer k κ c₁ cΓ
          (criticalCausalShells (criticalHalfCutoff outer)
            (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
              reference) z Z reference k) := by
  obtain ⟨ε₀, t₀, κ, c₁, cΓ, hε₀, hε₀h, ht₀, hκ, hc₁, hcΓ, hshell⟩ :=
    criticalRunningShell_sourceRGShellBounds outer
  obtain ⟨ε₂, hε₂, -, hhist⟩ :=
    criticalNormalization_regime outer.shell.dStar.property ht₀ hε₀
  refine ⟨min ε₂ ε₀, κ, c₁, cΓ, lt_min hε₂ hε₀, hκ, hc₁, hcΓ, ?_⟩
  intro z Z hz0 hZ0 hstep reference j hz k hk
  rw [criticalCausalShells_eq_outer outer z Z hz0 hZ0 reference k]
  apply hshell k (z k) (Z (k - 1)) reference ((hz k hk).trans (min_le_right _ _))
  cases k with
  | zero => exact Or.inr (Or.inl (by simp [hZ0, hε₀.le]))
  | succ k =>
    obtain ⟨hpos, hreg⟩ := hhist z Z hZ0 hstep k
      (fun i hi => (hz i (by omega)).trans (min_le_left _ _))
    simp only [Nat.add_sub_cancel]
    rcases hreg with h | h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨hpos, ?_⟩)
      simpa [infraredScale] using h

/-- The source-tree history bounds (`SourceRGHistoryBounds`, Theorem 5.17 [`thm:conditional-renormalized-trees`])
for the shells in the outer chart, from the local-coefficient and
normalization-ratio bounds alone: the shell clause is supplied by
`criticalCausalShells_sourceRGShellBounds`. The prescribed history uses the
ratios `1 + z_{k+1}` of the flow (`CriticalFlowFixedDispersionStatement`). -/
theorem criticalCausalShells_sourceRGHistoryBounds (outer : AdaptedInfraredCutoffData) :
    ∃ ε₁ κ c₁ cΓ : ℝ, 0 < ε₁ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ ε : ℝ, ε ≤ ε₁ →
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ (reference : Bool) (H : JetKernelPrescribedHistory) (j : ℕ),
        (∀ k, H.normalization k = 1 + (z (k + 1) : ℂ)) →
        (∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ ε) →
        (∀ k ≤ j, |z (k + 1)| ≤ ε) →
        SourceRGHistoryBounds outer κ c₁ cΓ ε j
          (criticalCausalShells (criticalHalfCutoff outer)
            (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
              reference) z Z reference) H := by
  obtain ⟨ε₁, κ, c₁, cΓ, hε₁, hκ, hc₁, hcΓ, hshell⟩ :=
    criticalCausalShells_sourceRGShellBounds outer
  refine ⟨ε₁, κ, c₁, cΓ, hε₁, hκ, hc₁, hcΓ, ?_⟩
  intro ε hε z Z hz0 hZ0 hstep reference H j hnorm hloc hz k hk
  refine ⟨hloc k hk, ?_, ?_⟩
  · rw [hnorm k, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hz k hk
  · apply hshell z Z hz0 hZ0 hstep reference j _ k hk
    intro i hi
    cases i with
    | zero => rw [hz0, abs_zero]; exact hε₁.le
    | succ i => exact (hz i (by omega)).trans hε

/-! ### Smaller line exponents -/

/-- The generic shell bounds hold for every line exponent `κ` below a
threshold depending only on the chart and the jet constants (the
stretched-exponential decay at rate `c` implies it at every smaller rate).
This lets the tree exponent be matched to the endpoint-norm margin. -/
theorem sourceRGShellBounds_of_rescaledJets_le (D : AdaptedInfraredCutoffData) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ c₁ cΓ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        SourceRGShellBounds D j κ c₁ cΓ G := by
  obtain ⟨C, c, hC, hc, hspatial⟩ := shellMultiplier_uniform_spatial_through_four D A B hA hB
  refine ⟨c / 2, by positivity, ?_⟩
  intro κ hκ hκc
  let R := adaptedRescaledSupportRadius D
  let Bm := A * ((MeasureTheory.volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  have hBm : 0 < Bm := by dsimp [Bm]; positivity
  let K := 2 * ‖jetAdaptedMomentumInverse D‖ + 1
  have hK : 1 ≤ K := by
    dsimp [K]; have := norm_nonneg (jetAdaptedMomentumInverse D); linarith
  refine ⟨C, ((2 * Real.pi) ^ 2)⁻¹ * Bm * K ^ 4, hC, by positivity, ?_⟩
  intro j G hG hsupp hjets
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 :=
    Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hmass (w : Fin 2) : ∫ q, ‖G w q‖ ≤ Bm * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hsm := shellRescaledMultiplier_contDiff (hG w) s
    have hsup := shellRescaledMultiplier_support_ball D j (hsupp w)
    have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) R) hsup A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjets w q 0 0)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      A * (MeasureTheory.volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hbound
    calc
      s * ∫ q, ‖shellRescaledMultiplier (G w) s q‖ ≤
          s * (A * (MeasureTheory.volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal) :=
        mul_le_mul_of_nonneg_left hbound hs.le
      _ ≤ s * Bm := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        dsimp [Bm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hA.le
      _ = Bm * s := by ring
  have hc' : 0 < 2 * κ := by positivity
  have hspatial' : ∀ w (a b : ℕ), a + b ≤ 4 →
      Summable (fun x : ℤ × ℤ => Real.exp ((2 * κ / 2) * Real.sqrt
          (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
        ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)‖) ∧
      infraredWeightedL1 (infraredScale D.shell j) (2 * κ)
          (fun x : ℤ × ℤ =>
            shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)) ≤
        C * infraredScale D.shell j ^ (a + b) / infraredScale D.shell j := by
    intro w a b hab
    obtain ⟨hsum, hL1⟩ := hspatial j (G w) (hG w) (hsupp w) (hjets w) a b hab
    have hle : ∀ x : ℤ × ℤ, Real.exp ((2 * κ / 2) * Real.sqrt
          (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
        ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)‖ ≤
        Real.exp ((c / 2) * Real.sqrt
          (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
        ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)‖ := by
      intro x
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      linarith
    have hsum' := Summable.of_nonneg_of_le (fun x => by positivity) hle hsum
    refine ⟨hsum', ?_⟩
    unfold infraredWeightedL1 at hL1 ⊢
    exact (Summable.tsum_le_tsum hle hsum' hsum).trans hL1
  have hline := sourceRGShellPairing_lineControl_of_spatial D j G hG hGc C (2 * κ) hC.le hc'
    hspatial'
  have htree := sourceRGShellPairing_treeControl_of_massLine D j G
    (fun w => (hG w).continuous) hGc hzero Bm K (2 * κ / 2) C hBm hK
    (by positivity) hC le_rfl hmass hline
  rw [show 2 * κ / 2 = κ by ring] at htree
  exact ⟨⟨hsupp, htree⟩, fun w => contDiff_infty.mp (hG w)⟩

end TiltedIsing.Impl.RG

/-!
## `criticalRunningShell_sourceRGShellBounds`

```lean
theorem criticalRunningShell_sourceRGShellBounds (D: AdaptedInfraredCutoffData):
 ∃ ε₀ t₀ κ c₁ cΓ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
 ∀ (j: ℕ) (z Z: ℝ) (reference: Bool), |z| ≤ ε₀ →
 (reference = true ∨ |Z - 1| ≤ ε₀ ∨ (0 < Z ∧ infraredScale D.shell j ≤ t₀ * Z)) →
 SourceRGShellBounds D j κ c₁ cΓ (fun w => jetWickAdaptedRunningMultiplier D j w
 (fun q => 1 + (z: ℂ) * (adaptedInfraredCutoff D j q: ℂ)) (Z: ℂ)
 (1 + (z: ℂ)) reference)
```

* Source: the absorbed shell of §5.4.2 [`sec:critical-flow`] in the fields normalized by
 `Z_{j+1} = Z(1+z)` (`criticalAbsorbedShell_formula`); the shell hypotheses of
 Theorem 5.17 [`thm:conditional-renormalized-trees`], in the carrier;
 the estimates of the proof of Lemma 5.18 [`lem:infrared-covariance`].
* Quantifiers: the chart `D` first; then thresholds `ε₀, t₀` and the shell
 constants, depending only on `D`; then every scale `j`, every real scalar
 jet `z` and normalization `Z`, and both shell kinds.
* Hypotheses: `|z| ≤ ε₀`, and the normalization in one of two regimes:
 `|Z - 1| ≤ ε₀`, or `s_j ≤ t₀ Z` (normalized remainder small). The reference
 shell (`E_ω = 0`, §5.4.2 [`sec:critical-flow`]) needs no condition on `Z`.
* Proof: scale-one form `(1+z) f(u) / d(u)` with
 `d = (1 + zχ(Au)) L + (s_j/Z) Ẽ_j` (`jetWickAdaptedRunningMultiplier_rescaled`);
 lower bound of `d` on the unit annulus in both regimes
 (`criticalRescaledRunningDenominator_lower`; for `Z` near one through
 `d = Z⁻¹ N_j + (1 + zχ - Z⁻¹) L` and the lower bound of the normalized
 dispersion `N_j`); ball jets of `d` from those of `χ∘A`, `L` and the
 normalized quadratic remainder; reciprocal and product jets; then
 `sourceRGShellBounds_of_rescaledJets`.
* Why two regimes: `d` interpolates between `(1+zχ)L` and `N_j`; for
 intermediate `Z` and a non-small outer scale the combination
 `(1-Z⁻¹)L + Z⁻¹ N_j` can vanish, since the chart only gives `|L|, |N_j| ≳ |u|`
 separately. Along a small history the regimes cover every step
 (`criticalNormalization_regime`).

## `criticalCausalShells_sourceRGShellBounds`

```lean
theorem criticalCausalShells_sourceRGShellBounds (outer: AdaptedInfraredCutoffData):
 ∃ ε₁ κ c₁ cΓ : ℝ, 0 < ε₁ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
 ∀ (z Z: ℕ → ℝ), z 0 = 0 → Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
 ∀ (reference: Bool) (j: ℕ), (∀ k ≤ j, |z k| ≤ ε₁) →
 ∀ k ≤ j, SourceRGShellBounds outer k κ c₁ cΓ
 (criticalCausalShells (criticalHalfCutoff outer)
 (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
 reference) z Z reference k)
```

* Source: Theorem 5.17 [`thm:conditional-renormalized-trees`] (shell hypothesis), §5.4.2 [`sec:critical-flow`] (shells,
 `Z_{j+1} = Z_j(1+z)`), (step `k` integrates the shell carrying `z_k`),
 (smooth multipliers).
* Chart: the flow (`CriticalFlowFixedDispersionStatement`) integrates the
 shells `criticalCausalShells (criticalHalfCutoff outer) …`; by the 
 `criticalCausalShells_eq_outer` the step-`k` shell is the outer chart's
 ordinary step-`k` running multiplier with `z_k` and `Z_{k-1}`, so its
 support is `adaptedInfraredMomentumAnnulus outer k`. In the half chart the
 step-`k` shell lies in the half chart's annulus `k-1`, so
 `SourceRGShellBounds (criticalHalfCutoff outer) k` fails by support; the
 outer chart is the one in which the tree hypotheses can hold
 (`criticalCausalIntegratedKernel_eq_outer` transports the recursion).
* Hypotheses: `Z_0 = 1`, `z_0 = 0`, the recursion `Z_{k+1} = Z_k(1+z_{k+1})`
 (fields of `ReferenceNormalizationRecursion`), and the prefix bound
 `|z_k| ≤ ε₁` for `k ≤ j`. No bound on `Z_j - 1` is assumed: `Z_j` is the
 cumulative normalization, and only the ratios are small.

## `criticalCausalShells_sourceRGHistoryBounds`

```lean
theorem criticalCausalShells_sourceRGHistoryBounds (outer: AdaptedInfraredCutoffData):
 ∃ ε₁ κ c₁ cΓ : ℝ, 0 < ε₁ ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
 ∀ ε : ℝ, ε ≤ ε₁ →
 ∀ (z Z: ℕ → ℝ), z 0 = 0 → Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
 ∀ (reference: Bool) (H: JetKernelPrescribedHistory) (j: ℕ),
 (∀ k, H.normalization k = 1 + (z (k + 1): ℂ)) →
 (∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ ε) →
 (∀ k ≤ j, |z (k + 1)| ≤ ε) →
 SourceRGHistoryBounds outer κ c₁ cΓ ε j
 (criticalCausalShells (criticalHalfCutoff outer)
 (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
 reference) z Z reference) H
```

* Source: Theorem 5.17 [`thm:conditional-renormalized-trees`] ("local coefficients bounded by `ε` and `|Z_{k+1}/Z_k − 1| ≤ ε`" and the
 uniform shell bounds for the normalized propagators).
* The normalization field of the flow's prescribed history is
 `fun k => 1 + z (k+1)` (`CriticalFlowFixedDispersionStatement`); the 
 outer history `criticalOuterHistory` keeps it.
* The shell clause is derived; the local and ratio clauses are the premises.
-/
