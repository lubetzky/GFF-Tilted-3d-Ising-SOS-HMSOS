-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneSampling
public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
public import TiltedIsing.Impl.Reference.GMT17NativePlaneUniform
import Mathlib.Tactic

/-! # The shell line along a convergent incoming ratio

The generated ratio must be controlled before passing to the next
shell in (6.43)–(6.45). The line limit is stable under convergence
of that ratio at any fixed scale. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter
open scoped Topology

private theorem norm_positionCharacter (p : ℝ × ℝ) (x : Position) :
    ‖positionCharacter p x‖ = 1 := by
  rw [positionCharacter, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem covariance_difference_bound (n j : ℕ) (a b : Leg) (z w : ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : ℝ × ℝ, ‖covarianceLift j z a.2 p - covarianceLift j w a.2 p‖ < ε) :
    ‖finiteCovariance n j z a b - finiteCovariance n j w a b‖ ≤ ε := by
  by_cases hab : a.2 = b.2
  · rw [finiteCovariance, finiteCovariance, ite_eq_left hab, ite_eq_left hab,
      ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
    have hterm (p : Site n) :
        ‖positionCharacter (-finiteModeMomentum p) (a.1 - b.1) *
            covarianceMultiplier j z a.2 (finiteModeMomentum p) -
          positionCharacter (-finiteModeMomentum p) (a.1 - b.1) *
            covarianceMultiplier j w a.2 (finiteModeMomentum p)‖ ≤ ε := by
      rw [covarianceMultiplier_finiteMode_eq_lift, covarianceMultiplier_finiteMode_eq_lift,
        ← mul_sub, norm_mul, norm_positionCharacter, one_mul]
      exact (h _).le
    have hL : (side n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (side n)
    calc
      _ ≤ ((side n : ℝ) ^ 2)⁻¹ * (∑ _ : Site n, ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hterm p)
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
          nsmul_eq_mul, Nat.cast_mul]
        field_simp
  · simp [finiteCovariance, hab, hε.le]

/-- Fixed-scale limit of (6.43) when the incoming ratio converges inside the
unit disc. This applies to generated ratios once the preceding readout
has a fixed-scale thermodynamic limit. -/
theorem finiteCovariance_tendsto_plane_of_tendsto (j : ℕ) (a b : Leg)
    {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => finiteCovariance n j (u n) a b) atTop (𝓝 (planeCovariance j z a b)) := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hnr : ∀ᶠ n in atTop, ‖u n‖ < r := (tendsto_order.1 hu.norm).2 r hzr
  have hfixed := Metric.tendsto_nhds.1 (finiteCovariance_tendsto_plane j hz a b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := covarianceLift_uniform_ratio j a.2 hr (show 0 < ε / 2 by positivity)
  filter_upwards [hnr, Metric.tendsto_nhds.1 hu δ hδ, hfixed (ε / 2) (by positivity)] with n hn hd hf
  have hbnd := covariance_difference_bound n j a b (u n) z (show 0 < ε / 2 by positivity)
    (h (u n) z hn.le hzr.le hd)
  calc
    _ ≤ dist (finiteCovariance n j (u n) a b) (finiteCovariance n j z a b) +
        dist (finiteCovariance n j z a b) (planeCovariance j z a b) := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm]; linarith

end TiltedIsing.Impl.Reference.GMT17Native
