-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceGramShell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Quadratic Taylor remainder of the actual dispersion

The estimates here derive `D_ω-L_ω=O(|q|²)` from the dispersion's
Gevrey bounds and its actual differential (the proof of Lemma 5.18 [`lem:infrared-covariance`]).
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- A global second-derivative bound controls variation of the differential. -/
theorem infrared_fderiv_sub_le {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (hb : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) (p q : ℝ × ℝ) :
    ‖fderiv ℝ f (p + q) - fderiv ℝ f p‖ ≤ M * ‖q‖ := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hsecond (y : ℝ × ℝ) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb y
  simpa only [add_sub_cancel_left] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun y _ => hdf.differentiable (by simp) y)
      (fun y _ => hsecond y) convex_univ (Set.mem_univ p) (Set.mem_univ (p + q))

/-- A twice-differentiable Taylor bound with no remainder supplied as a premise. -/
theorem infrared_quadratic_taylor_bound {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M)
    (p q : ℝ × ℝ) :
    ‖f (p + q) - f p - fderiv ℝ f p q‖ ≤ M * ‖q‖ ^ 2 := by
  let H := fun y : ℝ × ℝ => f (p + y) - f p - fderiv ℝ f p y
  have hsm : ContDiff ℝ ∞ H :=
    ((hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
      (fderiv ℝ f p).contDiff
  have hd (y : ℝ × ℝ) : fderiv ℝ H y = fderiv ℝ f (p + y) - fderiv ℝ f p := by
    have hh := ((hf.differentiable (by simp) (p + y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_add p)).sub_const (f p)
    have hh' : HasFDerivAt H (fderiv ℝ f (p + y) - fderiv ℝ f p) y := by
      convert hh.sub (fderiv ℝ f p).hasFDerivAt using 1 <;> ext z <;> simp [H]
    exact hh'.fderiv
  have hball : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) ‖q‖,
      ‖fderiv ℝ H y‖ ≤ M * ‖q‖ := by
    intro y hy
    rw [hd]
    have hy' : ‖y‖ ≤ ‖q‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact (infrared_fderiv_sub_le hf M hb p y).trans (mul_le_mul_of_nonneg_left hy' hM)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (x := (0 : ℝ × ℝ)) (y := q)
    (fun y (_ : y ∈ Metric.closedBall (0 : ℝ × ℝ) ‖q‖) => hsm.differentiable (by simp) y)
    hball (convex_closedBall (0 : ℝ × ℝ) ‖q‖)
    (by simp) (by simp : q ∈ Metric.closedBall (0 : ℝ × ℝ) ‖q‖)
  simpa [H, pow_two, mul_assoc] using h

/-- A single quadratic Taylor constant applies to every flavor and momentum. -/
theorem localDispersion_sub_linear_uniform_quadratic (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ flavor q,
      ‖localDispersion D flavor q - linearDispersion D flavor q‖ ≤
        C * momentumNorm q ^ 2 := by
  obtain ⟨hf, A, R, hA, hR, hb⟩ := D.D_gevreyTwo
  let M := A * R ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro flavor q
  have h := infrared_quadratic_taylor_bound hf M hM.le (hb 2) (D.p flavor) q
  rw [D.zero, sub_zero, (D.hasDifferential flavor).fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg q) (momentumProductNorm_le q) 2) hM.le)

/-- Cancellation of the linear Taylor term removes both inverse powers
of the shell radius from the comparison multiplier. -/
theorem shellMultiplier_sub_linear_uniform_bound (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor q,
      ‖shellMultiplier D j flavor q - linearShellMultiplier D j flavor q‖ ≤ C := by
  obtain ⟨A, hA, htaylor⟩ := localDispersion_sub_linear_uniform_quadratic D
  obtain ⟨c, hlower⟩ := local_and_linear_dispersion_lower_bound D
  have hc : 0 < c.1 := c.property
  refine ⟨A / c.1 ^ 2, by positivity, ?_⟩
  intro j flavor q
  by_cases hq : q ∈ infraredMomentumAnnulus D j
  · have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
    have hrad : 0 < momentumNorm q := (by
      change infraredScale D j / 2 ≤ momentumNorm q ∧ _ at hq
      exact (half_pos hs).trans_le hq.1)
    have hchart : momentumNorm q ≤ 4 * D.dStar.1 := by
      change _ ∧ momentumNorm q ≤ 2 * infraredScale D j at hq
      have := infraredScale_le_dStar D j
      linarith [D.dStar.property]
    obtain ⟨hd, hl⟩ := hlower flavor q hchart
    have hlow : 0 < c.1 * momentumNorm q := mul_pos c.property hrad
    have hdpos := hlow.trans_le hd
    have hlpos := hlow.trans_le hl
    have hdn : localDispersion D flavor q ≠ 0 := norm_pos_iff.mp hdpos
    have hln : linearDispersion D flavor q ≠ 0 := norm_pos_iff.mp hlpos
    have he : shellMultiplier D j flavor q - linearShellMultiplier D j flavor q =
        (infraredShellCutoff D j q : ℂ) *
        (linearDispersion D flavor q - localDispersion D flavor q) /
        (localDispersion D flavor q * linearDispersion D flavor q) := by
      rw [shellMultiplier, dif_pos hdn, linearShellMultiplier, dif_pos hln]
      field_simp
    rw [he, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_sub_rev]
    have hnum := infraredShellCutoff_abs_le_one D j q
    calc
      _ ≤ (1 * (A * momentumNorm q ^ 2)) /
          ((c.1 * momentumNorm q) * (c.1 * momentumNorm q)) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hnum (htaylor flavor q) (norm_nonneg _) (by norm_num))
          (mul_pos hlow hlow) (mul_le_mul hd hl hlow.le (norm_nonneg _))
      _ = _ := by field_simp
  · rw [shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq,
      linearShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq]
    simp only [sub_self, norm_zero]
    positivity

end TiltedIsing.Impl.RG
