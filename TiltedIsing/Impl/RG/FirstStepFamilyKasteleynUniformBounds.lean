-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternPressure
public import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-!
# Uniform lower bounds on compact liquid weight sets: free pressure, boundary scale, root distance

 The moving first step fixes its scale threshold through three
weight-dependent positive quantities: the free pressure `P_free(w)` of the fat-node margin
`E_C(2ec) √(C.scale) ≤ P_free(w)/32` (the proof of Lemma 5.27 [`lem:moving-first-integration`], via `fatPatternPositivePressure`, §5.1 [`sec:fat-determinant`]), the boundary scale `firstIntegrationBoundaryScale w = (π − max(θ₁, θ₂))/2` keeping the
cutoff balls in the momentum square (§5.3 [`sec:first-integration`]), and the separation `‖p⁺ − p⁻‖` of the two
bare zeros. Each is bounded below by a positive constant on every compact liquid weight set
(the proof of Theorem 5.39 [`thm:canonical-local-limit`] uses that the shell, endpoint and
normalization bounds are uniform on compact liquid weight sets).

* The free pressure: by Jensen's formula (`fatPatternPositivePressure`), after relabelling so that
  the first weight is the maximal one `u.a = 1`,
  `P_free(w) = (2π)⁻¹ ∫_{-π}^{π} log max(1, |u.b + u.c e^{it}|) dt`. The integrand is nonnegative.
  With the triangle gap `g = a + b + c − 2 > 0` (positive by the strict triangle inequality at the
  maximal weight), `u.b + u.c ≥ 1 + g`, and `u.b, u.c ≤ 1`,
  `|u.b + u.c e^{it}|² = (u.b + u.c)² − 2 u.b u.c (1 − cos t) ≥ (1 + g)² − t² ≥ (1 + g/2)²` for
  `t² ≤ g`. Hence `P_free(w) ≥ (2π)⁻¹ · 2τ · log(1 + g/2)` with `τ = min(√g, 1)`
  (`freeDimerPressure_ge_lowerBound`), and `g` is continuous and positive on the compact
  coordinate image.
* The boundary scale and the root distance (`‖p⁺ − p⁻‖ ≥ 2θ₁`) are continuous positive functions of
  the angle coordinates `θ₁, θ₂`.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-! ### The triangle gap -/

/-- The triangle gap `a + b + c − 2` of a normalized liquid weight (`max(a, b, c) = 1`). -/
noncomputable def liquidTriangleGap (w : LiquidHoneycombWeights) : ℝ := w.a + w.b + w.c - 2

/-- Each normalized weight is at most `1`. -/
theorem liquidWeights_le_one (w : LiquidHoneycombWeights) : w.a ≤ 1 ∧ w.b ≤ 1 ∧ w.c ≤ 1 := by
  have h := w.max_eq_one
  refine ⟨?_, ?_, ?_⟩
  · rw [← h]; exact le_max_left _ _
  · rw [← h]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [← h]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- The triangle gap is positive: the strict triangle inequality at the maximal weight. -/
theorem liquidTriangleGap_pos (w : LiquidHoneycombWeights) : 0 < liquidTriangleGap w := by
  have h := w.max_eq_one
  unfold liquidTriangleGap
  rcases max_choice w.a (max w.b w.c) with h1 | h1
  · rw [h1] at h; linarith [w.a_lt]
  · rw [h1] at h
    rcases max_choice w.b w.c with h2 | h2
    · rw [h2] at h; linarith [w.b_lt]
    · rw [h2] at h; linarith [w.c_lt]

/-- The relabelling of `fatPatternPositivePressure` permutes the weights. -/
theorem pressureRelabelFirstMax_sum (w : LiquidHoneycombWeights) :
    (pressureRelabelFirstMax w).a + (pressureRelabelFirstMax w).b + (pressureRelabelFirstMax w).c =
      w.a + w.b + w.c := by
  unfold pressureRelabelFirstMax
  split_ifs <;> simp only [swapABLiquidWeights, swapBCLiquidWeights] <;> ring

/-! ### The pointwise bound on the Jensen integrand -/

/-- `|b + c e^{it}| ≥ 1 + g/2` when `0 < b, c ≤ 1`, `b + c ≥ 1 + g` and `t² ≤ g`. -/
theorem norm_add_mul_exp_I_ge {b c g t : ℝ} (hb : 0 < b) (hc : 0 < c) (hb1 : b ≤ 1)
    (hc1 : c ≤ 1) (hg : 0 ≤ g) (hbc : 1 + g ≤ b + c) (ht : t ^ 2 ≤ g) :
    1 + g / 2 ≤ ‖(b : ℂ) + (c : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ := by
  set z : ℂ := (b : ℂ) + (c : ℂ) * Complex.exp (Complex.I * (t : ℂ)) with hz
  have hexp : Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : z.re = b + c * Real.cos t := by
    rw [hz, hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : z.im = c * Real.sin t := by
    rw [hz, hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hsq : ‖z‖ ^ 2 = b ^ 2 + c ^ 2 + 2 * b * c * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have := Real.sin_sq_add_cos_sq t
    nlinarith [this]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have hbc0 : 0 ≤ b * c := by positivity
  have hbc1 : b * c ≤ 1 := by nlinarith
  have hlow : (1 + g / 2) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hsq]
    have h1 : b ^ 2 + c ^ 2 + 2 * b * c * Real.cos t ≥ (b + c) ^ 2 - b * c * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcos (by positivity : (0 : ℝ) ≤ 2 * b * c)]
    have h2 : b * c * t ^ 2 ≤ g := by
      have := mul_le_mul hbc1 ht (sq_nonneg t) zero_le_one
      linarith
    have h3 : (1 + g) ^ 2 ≤ (b + c) ^ 2 := by nlinarith
    nlinarith
  by_contra hlt
  have hlt' : ‖z‖ < 1 + g / 2 := lt_of_not_ge hlt
  nlinarith [norm_nonneg z]

/-! ### The free pressure -/

/-- The explicit lower bound `(2π)⁻¹ · 2 min(√g, 1) · log(1 + g/2)` of the free pressure in terms
of a lower bound `g` of the triangle gap. -/
noncomputable def freeDimerPressureLowerBound (g : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (2 * min (Real.sqrt g) 1 * Real.log (1 + g / 2))

theorem freeDimerPressureLowerBound_pos {g : ℝ} (hg : 0 < g) : 0 < freeDimerPressureLowerBound g := by
  unfold freeDimerPressureLowerBound
  have hτ : 0 < min (Real.sqrt g) 1 := lt_min (Real.sqrt_pos.mpr hg) one_pos
  have hl : 0 < Real.log (1 + g / 2) := Real.log_pos (by linarith)
  positivity

/-- **The free pressure is bounded below through the triangle gap** (Jensen's formula,
`fatPatternPositivePressure`, §5.1 [`sec:fat-determinant`]). -/
theorem freeDimerPressure_ge_lowerBound (w : LiquidHoneycombWeights) {g : ℝ} (hg : 0 < g)
    (hgw : g ≤ liquidTriangleGap w) :
    freeDimerPressureLowerBound g ≤ freeDimerPressure w := by
  obtain ⟨hP, -⟩ := fatPatternPositivePressure w
  set u := pressureRelabelFirstMax w with hu
  have hsum := pressureRelabelFirstMax_sum w
  obtain ⟨hua, hub, huc⟩ := liquidWeights_le_one u
  have hbc : 1 + g ≤ u.b + u.c := by
    unfold liquidTriangleGap at hgw
    linarith
  let f : ℝ → ℝ := fun t =>
    Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖)
  have hcont : Continuous f := by
    have hin : Continuous fun t : ℝ =>
        max 1 ‖(u.b : ℂ) + (u.c : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ := by fun_prop
    exact hin.log (fun t => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
  have hnonneg : ∀ t, 0 ≤ f t := fun t => Real.log_nonneg (le_max_left _ _)
  let τ := min (Real.sqrt g) 1
  have hτ0 : 0 < τ := lt_min (Real.sqrt_pos.mpr hg) one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτπ : τ ≤ Real.pi := hτ1.trans (by linarith [Real.pi_gt_three])
  have hτg : τ ^ 2 ≤ g := by
    have h := pow_le_pow_left₀ hτ0.le (min_le_left (Real.sqrt g) 1) 2
    rwa [Real.sq_sqrt hg.le] at h
  have hpoint : ∀ t ∈ Set.Icc (-τ) τ, Real.log (1 + g / 2) ≤ f t := by
    intro t ht
    have ht2 : t ^ 2 ≤ g := by
      have : t ^ 2 ≤ τ ^ 2 := sq_le_sq' ht.1 ht.2
      linarith
    have hn := norm_add_mul_exp_I_ge u.b_pos u.c_pos hub huc hg.le hbc ht2
    exact Real.log_le_log (by linarith) (hn.trans (le_max_right _ _))
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hcont.intervalIntegrable a b
  have hmono : ∫ t in (-τ)..τ, f t ≤ ∫ t in (-Real.pi)..Real.pi, f t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hτπ
      (Filter.Eventually.of_forall hnonneg) (hint _ _)
  have hconst : ∫ t in (-τ)..τ, Real.log (1 + g / 2) ≤ ∫ t in (-τ)..τ, f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  have hP' : freeDimerPressure w = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f t := hP
  rw [hP']
  unfold freeDimerPressureLowerBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 2 * τ * Real.log (1 + g / 2) = (τ - -τ) * Real.log (1 + g / 2) := by ring
  change 2 * τ * Real.log (1 + g / 2) ≤ _
  rw [this]
  exact hconst.trans hmono

/-! ### Uniform bounds on compact weight sets -/

/-- **Uniform positive lower bound of the free pressure** on a compact liquid weight set. -/
theorem freeDimerPressure_uniform_lowerBound (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w := by
  let g : (Fin 3 → ℝ) → ℝ := fun v => v 0 + v 1 + v 2 - 2
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' W.weights) := by
    exact Continuous.continuousOn (by fun_prop)
  have hgw : ∀ w : LiquidHoneycombWeights,
      g (coefficientRgLiquidWeightCoordinates w) = liquidTriangleGap w := by
    intro w
    simp [g, coefficientRgLiquidWeightCoordinates, liquidTriangleGap]
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < g v := by
    rintro v ⟨w, -, rfl⟩
    rw [hgw]
    exact liquidTriangleGap_pos w
  obtain ⟨g₀, hg₀, hg₀K⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact hg hpos
  refine ⟨freeDimerPressureLowerBound g₀, freeDimerPressureLowerBound_pos hg₀, fun w hw => ?_⟩
  exact freeDimerPressure_ge_lowerBound w hg₀ ((hg₀K _ ⟨w, hw, rfl⟩).trans_eq (hgw w))

/-- **Uniform positive lower bound of the boundary scale** on a compact liquid weight set. -/
theorem firstIntegrationBoundaryScale_uniform_lowerBound (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ w ∈ W.weights, β₀ ≤ firstIntegrationBoundaryScale w := by
  let g : (Fin 3 → ℝ) → ℝ := fun v =>
    (Real.pi - max (kasteleynCoordinateAngle₁ v) (kasteleynCoordinateAngle₂ v)) / 2
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' W.weights) := by
    have h1 := kasteleynCoordinateAngle₁_continuousOn W
    have h2 := kasteleynCoordinateAngle₂_continuousOn W
    have hmax : ContinuousOn (fun v => max (kasteleynCoordinateAngle₁ v) (kasteleynCoordinateAngle₂ v))
        (coefficientRgLiquidWeightCoordinates '' W.weights) :=
      continuous_max.comp_continuousOn (h1.prodMk h2)
    exact (continuousOn_const.sub hmax).div_const 2
  have hgw : ∀ w : LiquidHoneycombWeights,
      g (coefficientRgLiquidWeightCoordinates w) = firstIntegrationBoundaryScale w := by
    intro w
    simp only [g, kasteleynCoordinateAngle₁_coordinates, kasteleynCoordinateAngle₂_coordinates,
      firstIntegrationBoundaryScale]
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < g v := by
    rintro v ⟨w, -, rfl⟩
    rw [hgw]
    exact firstIntegrationBoundaryScale_pos w
  obtain ⟨β₀, hβ₀, hβ₀K⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact hg hpos
  exact ⟨β₀, hβ₀, fun w hw => (hβ₀K _ ⟨w, hw, rfl⟩).trans_eq (hgw w)⟩

/-- `‖p⁺ − p⁻‖ ≥ 2θ₁`. -/
theorem liquidRoot_distance_ge (w : LiquidHoneycombWeights) :
    2 * liquidRootAngle₁ w ≤ ‖liquidRootPlus w - liquidRootMinus w‖ := by
  have h := norm_fst_le (liquidRootPlus w - liquidRootMinus w)
  have hθ := (liquidRootAngles_mem_Ioo w).1
  have hfst : (liquidRootPlus w - liquidRootMinus w).1 = 2 * liquidRootAngle₁ w := by
    simp [liquidRootPlus, liquidRootMinus]; ring
  rw [hfst, Real.norm_eq_abs, abs_of_pos (by linarith [hθ.1])] at h
  exact h

/-- **Uniform positive lower bound of the root distance** on a compact liquid weight set. -/
theorem liquidRoot_distance_uniform_lowerBound (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ w ∈ W.weights, δ₀ ≤ ‖liquidRootPlus w - liquidRootMinus w‖ := by
  let g : (Fin 3 → ℝ) → ℝ := fun v => 2 * kasteleynCoordinateAngle₁ v
  have hg : ContinuousOn g (coefficientRgLiquidWeightCoordinates '' W.weights) :=
    continuousOn_const.mul (kasteleynCoordinateAngle₁_continuousOn W)
  have hgw : ∀ w : LiquidHoneycombWeights,
      g (coefficientRgLiquidWeightCoordinates w) = 2 * liquidRootAngle₁ w := by
    intro w
    simp only [g, kasteleynCoordinateAngle₁_coordinates]
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < g v := by
    rintro v ⟨w, -, rfl⟩
    rw [hgw]
    linarith [(liquidRootAngles_mem_Ioo w).1.1]
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact hg hpos
  exact ⟨δ₀, hδ₀, fun w hw =>
    ((hδ₀K _ ⟨w, hw, rfl⟩).trans_eq (hgw w)).trans (liquidRoot_distance_ge w)⟩

end TiltedIsing.Impl.RG

/-!
## Statements

* `freeDimerPressure_uniform_lowerBound (W) : ∃ P₀ > 0, ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w`.
  Source: the free pressure `P_free(w)` of the fat-node margin (the proof of Lemma 5.27 [`lem:moving-first-integration`]), positive by
  `prop:fat_pattern#positive-pressure` (§5.1 [`sec:fat-determinant`]); uniformity on compact weight sets is
  §5.5.2 [`sec:finite-volume-sources`]. Proof: Jensen's formula and the triangle gap (module docstring). No premise.
* `firstIntegrationBoundaryScale_uniform_lowerBound (W)`, `liquidRoot_distance_uniform_lowerBound (W)`:
  the same shape for the boundary scale (§5.3 [`sec:first-integration`]) and the bare-zero separation. No premise.
-/
