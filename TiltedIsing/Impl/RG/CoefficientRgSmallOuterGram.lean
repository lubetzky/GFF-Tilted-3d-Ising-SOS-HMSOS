-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
public import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # Gram reserve independent of the outer scale -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

private theorem infraredProfile_bounds (D : InfraredShellData) (q : ℝ × ℝ) :
    0 ≤ D.chi q ∧ D.chi q ≤ 1 := by
  have h0 : momentumNorm (0 : ℝ × ℝ) = 0 := by norm_num [momentumNorm]
  constructor
  · let R := max 2 (momentumNorm q)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hm : momentumNorm (R, (0 : ℝ)) = R := by
      simp [momentumNorm, Real.sqrt_sq hR]
    have h1 : D.chi (R, 0) = 0 := D.chi_zero _ (by rw [hm]; exact le_max_left _ _)
    rw [← h1]
    exact D.chi_antitone _ _ (by rw [hm]; exact le_max_right _ _)
  · rw [← D.chi_one 0 (by rw [h0]; norm_num)]
    exact D.chi_antitone _ _ (by rw [h0]; exact momentumNorm_nonneg q)

/-- Along a small causal normalization history the factor multiplying the
rescaled Taylor remainder is at most the outer scale. This bound does
not require the cumulative (Z) to stay near one (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalShell_curvatureFactor_le_outer
    (D : InfraredShellData) (z Z : ℕ → ℝ) (hZ₀ : Z 0 = 1)
    (hstep : ∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) (j : ℕ)
    (hz : ∀ k ≤ j, |z k| ≤ 1 / 4) :
    0 ≤ infraredScale D j / Z (j - 1) ∧ infraredScale D j / Z (j - 1) ≤ D.dStar.val := by
  have hlo (k : ℕ) (hk : k ≤ j) := (criticalNormalization_cumulative_bounds
    (ε₁ := 1 / 4) (by norm_num) le_rfl z Z hZ₀ hstep k (fun l hl => hz l (hl.trans hk))).1
  have hj : j - 1 ≤ j := Nat.sub_le _ _
  have hZ : 0 < Z (j - 1) := (by positivity : 0 < (3 / 4 : ℝ) ^ (j - 1)).trans_le (hlo _ hj)
  have hpow : (1 / 2 : ℝ) ^ j ≤ Z (j - 1) := calc
    _ ≤ (1 / 2 : ℝ) ^ (j - 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ ≤ (3 / 4 : ℝ) ^ (j - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := hlo _ hj
  refine ⟨div_nonneg (div_nonneg D.dStar.property.le (by positivity)) hZ.le, (div_le_iff₀ hZ).mpr ?_⟩
  rw [infraredScale, div_eq_mul_inv, ← inv_pow, ← one_div]
  exact mul_le_mul_of_nonneg_left hpow D.dStar.property.le

/-- The actual ordinary multiplier has a common rescaled size when
the rescaled Taylor remainder is bounded and the outer scale is
sufficiently small. Only this size, and not the higher jet constants,
enters the Gram estimate (Lemma 5.18 [`lem:infrared-covariance`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalShell_rescaled_norm_le_of_smallOuter
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℝ)
    (hz₀ : z 0 = 0) (hZ₀ : Z 0 = 1)
    (hstep : ∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) (j : ℕ)
    (hz : ∀ k ≤ j, |z k| ≤ 1 / 4) {E : ℝ}
    (hsmall : D.shell.dStar.val * E ≤ 1 / 8)
    (hcurv : ∀ w q, q ∈ criticalRescaledAnnulus D →
      ‖normalizedRescaledDispersionRemainder D.shell j w q‖ ≤ E) :
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false j
    ∀ w q, ‖shellRescaledMultiplier (g w) (infraredScale D.shell j) q‖ ≤ 5 := by
  intro g w q
  change ‖shellRescaledMultiplier
    (criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false j w)
    (infraredScale D.shell j) q‖ ≤ _
  rw [criticalCausalShells_eq_outer D z Z hz₀ hZ₀ false j]
  rw [jetWickAdaptedRunningMultiplier_rescaled D j w (z j) (Z (j - 1)) false]
  unfold criticalRunningShellParameter
  simp only [Bool.false_eq_true, ↓reduceIte]
  let μ := infraredScale D.shell j / Z (j - 1)
  obtain ⟨hμ₀, hμ⟩ := coefficientRgCausalShell_curvatureFactor_le_outer D.shell z Z hZ₀ hstep j hz
  by_cases hq : q ∈ criticalRescaledAnnulus D
  · let a : ℂ := 1 + (z j : ℂ) * (D.shell.chi (D.A q) : ℂ)
    let l := linearDispersion D.shell w q
    let e := (μ : ℂ) * normalizedRescaledDispersionRemainder D.shell j w q
    have ha : 3 / 4 ≤ ‖a‖ := by
      have hb := infraredProfile_bounds D.shell (D.A q)
      have hc : ‖(z j : ℂ) * (D.shell.chi (D.A q) : ℂ)‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hb.2).trans (hz _ le_rfl)
      exact (by linarith : (3 / 4 : ℝ) ≤ 1 - ‖(z j : ℂ) * (D.shell.chi (D.A q) : ℂ)‖).trans
        norm_one_add_ge
    have hl : 1 / 2 ≤ ‖l‖ := by
      dsimp [l]; rw [adaptedLinearDispersion_norm]; exact hq.1
    have he : ‖e‖ ≤ 1 / 8 := calc
      _ = μ * ‖normalizedRescaledDispersionRemainder D.shell j w q‖ := by
        rw [show e = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ₀]
      _ ≤ D.shell.dStar.val * E := mul_le_mul hμ (hcurv w q hq) (norm_nonneg _) D.shell.dStar.property.le
      _ ≤ _ := hsmall
    have hmain : 3 / 8 ≤ ‖a * l‖ := by
      rw [norm_mul]
      exact (by norm_num : (3 / 8 : ℝ) = (3 / 4) * (1 / 2)).le.trans
        (mul_le_mul ha hl (by norm_num) (norm_nonneg _))
    have hd : 1 / 4 ≤ ‖criticalRescaledRunningDenominator D j w (z j) μ q‖ := by
      have h := norm_sub_le (a * l + e) e
      rw [add_sub_cancel_right] at h
      change (1 / 4 : ℝ) ≤ ‖a * l + e‖
      linarith
    have hcut : ‖(adaptedRescaledShellCutoff D j q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, adaptedRescaledShellCutoff]
      have h1 := infraredProfile_bounds D.shell (D.A q)
      have h2 := infraredProfile_bounds D.shell (D.A ((2 : ℝ) • q))
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hz' : ‖(1 + (z j : ℂ))‖ ≤ 5 / 4 := by
      have h := norm_add_le (1 : ℂ) (z j : ℂ)
      rw [norm_one, Complex.norm_real, Real.norm_eq_abs] at h
      linarith [hz j le_rfl]
    have hdinv : ‖(criticalRescaledRunningDenominator D j w (z j) μ q)⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hd) (by norm_num : (0 : ℝ) < 1 / 4)).mpr hd |>.trans_eq (by norm_num)
    change ‖criticalRescaledRunningShell D j w (z j) μ q‖ ≤ 5
    rw [criticalRescaledRunningShell, norm_mul, norm_mul]
    exact (mul_le_mul hz' (mul_le_mul hcut hdinv (norm_nonneg _) zero_le_one)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  · have hcut : adaptedRescaledShellCutoff D j q = 0 := by
      by_contra h
      exact hq (adaptedRescaledShellCutoff_window D j q h)
    simp [criticalRescaledRunningShell, hcut]

/-- Given the weighted line bound from a shell realization, the Gram
constant can be replaced using only the rescaled multiplier size and
the inverse adapted chart bound. It is therefore possible to choose the
degree weight before the cutoff-dependent spatial exponent, as required
by the endpoint budget (Lemma 5.18 [`lem:infrared-covariance`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgCausalShell_gramReserve_of_rescaled_norm
    {I : ℝ} (hI : 0 < I) :
    ∃ cΓ : ℝ, 0 < cΓ ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
        (κ c₁ γ : ℝ), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
        (∀ w q, ‖shellRescaledMultiplier (G w) (infraredScale D.shell j) q‖ ≤ 5) →
        SourceRGShellBounds D j κ c₁ γ G → SourceRGShellBounds D j κ c₁ cΓ G := by
  let R := 2 * max I 1
  let K := 4 * I + 1
  let B := 5 * ((volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * B * K ^ 4, by positivity, ?_⟩
  intro D j G κ c₁ γ hinv hn ⟨⟨hsupp, ⟨T⟩⟩, hsm⟩
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 := Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hrad : adaptedRescaledSupportRadius D ≤ R :=
    mul_le_mul_of_nonneg_left (max_le_max hinv le_rfl) (by norm_num)
  have hmass (w : Fin 2) : ∫ q, ‖G w q‖ ≤ B * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hsup := (shellRescaledMultiplier_support_ball D j (hsupp w)).trans
      (Metric.closedBall_subset_closedBall hrad)
    have hb := infraredDirectionalJet_integral_le
      (shellRescaledMultiplier_contDiff (contDiff_infty.mpr (hsm w)) s)
      (1, 0) 0 (isCompact_closedBall (0 : ℝ × ℝ) R) hsup 5 (by norm_num) (fun q => by
        simpa [infraredDirectionalJet] using hn w q)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      5 * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hb
    rw [mul_comm B s]
    exact mul_le_mul_of_nonneg_left (hb.trans (by dsimp [B]; linarith)) hs.le
  refine ⟨⟨hsupp, sourceRGShellPairing_treeControl_of_massLine D j G
    (fun w => (hsm w 0).continuous) hGc hzero B K κ c₁ hB hK T.kappa_nonneg T.line_pos
    ?_ hmass (fun l m => ⟨T.line_summable l m, T.line_bound l m⟩)⟩, hsm⟩
  have h := (jetAdaptedMomentumInverse_norm_le D).trans
    (mul_le_mul_of_nonneg_left hinv (by norm_num))
  dsimp [K]
  linarith

end TiltedIsing.Impl.RG
