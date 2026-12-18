-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureFourier
import Mathlib.Tactic

/-! # Actual spatial derivatives of the normalized propagator difference

The factor `r=s_k/Z_k` survives Fourier integration, while the Fourier
measure and spatial derivatives contribute `s_k^(1+m)`
(the proof of Lemma 5.20 [`lem:running-curvature`]).
-/

public section
open MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

theorem RunningCurvatureShellBounds.difference_smooth {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) (s : ℝ) : ContDiff ℝ ∞ (S.difference s) := by
  rw [h.difference_eq_error hδ]
  exact contDiff_const.mul ((h.error_smooth hδ).comp (contDiff_id.const_smul _))

theorem RunningCurvatureShellBounds.difference_compactSupport {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) (s : ℝ) (hs : 0 < s) : HasCompactSupport (S.difference s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (2 * s))
  intro q hq
  have heq := congr_fun (h.difference_eq_error hδ s) q
  have hn : S.error (s⁻¹ • q) ≠ 0 := by
    intro hz
    exact hq (by rw [heq, hz, mul_zero])
  have hb := Metric.mem_closedBall.mp (S.error_support h.cut_support hn)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hb
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  have hh := mul_le_mul_of_nonneg_left hb hs.le
  simpa [hs.ne', mul_assoc, mul_comm, mul_left_comm] using hh

/-- Actual derivative/rescaling identity for the source difference. -/
theorem RunningCurvatureShellBounds.difference_multiPartial_rescale {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) (s : ℝ) (hs : 0 < s) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellInverseFourierInterpolation (S.difference s)) (a, b) x =
      -(S.ratio : ℂ) * ((s : ℂ) ^ (1 + (a + b)) * shellInverseFourierInterpolation
        (fun q => infraredMomentumPower a b q * S.error q) (s • x)) := by
  rw [shellInverseFourierInterpolation_multiPartial (h.difference_smooth hδ s)
    (h.difference_compactSupport hδ s hs),
    shellInverseFourierInterpolation_momentum_rescale _ s hs]
  have heq : (fun q => infraredMomentumPower a b q * S.difference s (s • q)) =
      fun q => -((S.ratio / s : ℝ) : ℂ) *
        (infraredMomentumPower a b q * S.error q) := by
    funext q
    rw [h.difference_eq_error hδ]
    simp only [smul_smul, inv_mul_cancel₀ hs.ne', mul_inv_cancel₀ hs.ne', one_smul]
    ring
  rw [heq, shellInverseFourierInterpolation_const_mul]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [Complex.ofReal_div]
  rw [show 2 + (a + b) = (1 + (a + b)) + 1 by omega, pow_succ]
  field_simp
  <;> ring

/-- Uniform spatial bounds of every fixed derivative multi-index, with
the small relative curvature as a multiplicative gain. -/
theorem runningCurvatureDifference_uniform_spatial_bound
    (δ A B K R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S : RunningCurvatureShell, RunningCurvatureShellBounds δ A B K R S →
    ∀ s : ℝ, 0 < s → ∀ x : ℝ × ℝ,
      ‖shellMultiPartial (shellInverseFourierInterpolation (S.difference s)) (a, b) x‖ ≤
        C * S.ratio * s ^ (1 + (a + b)) *
          Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    runningCurvatureError_uniform_fourier_decay δ A B K R hδ hA hB hK hR a b
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let T : ℝ := 2 * Real.pi * Real.sqrt 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨N * C, c / Real.sqrt T, by positivity, by positivity, ?_⟩
  intro S hS s hs x
  rw [hS.difference_multiPartial_rescale hδ s hs, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS.ratio_nonneg]
  have ht := infrared_scaledInverse_bound hC hc (hb S hS) s hs (1 + (a + b)) x
  calc
    _ ≤ S.ratio * ((N * C) * s ^ (1 + (a + b)) *
        Real.exp (-(c / Real.sqrt T) * Real.sqrt (s * momentumNorm x))) :=
      mul_le_mul_of_nonneg_left ht hS.ratio_nonneg
    _ = _ := by ring

end TiltedIsing.Impl.RG
