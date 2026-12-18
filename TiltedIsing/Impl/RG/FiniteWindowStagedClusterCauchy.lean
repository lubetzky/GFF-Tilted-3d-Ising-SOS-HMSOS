-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Liouville

/-! # A uniform geometric majorant for a family of Taylor coefficients -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Cauchy's estimate supplies the summable envelope once the order
coefficients agree with the Taylor coefficients on the larger disc.
The bound comes from continuity on the same compact product of discs. -/
theorem stagedLogCoefficients_summableBound_of_taylor
    {R ρ : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (F : ℂ × ℂ → ℂ)
    (hCont : ContinuousOn F (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 ρ))
    (hDiff : ∀ s : ℂ, ‖s‖ < ρ → DiffContOnCl ℂ (fun z => F (z, s)) (Metric.ball 0 R))
    (c : ℕ → ℂ → ℂ)
    (hTaylor : ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ →
      iteratedDeriv n (fun z => F (z, s)) 0 = (n.factorial : ℂ) * c n s) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ → ‖c n s‖ ≤ u n := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 ρ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hCont
  let B := max C 0
  refine ⟨fun n => B * R⁻¹ ^ n,
    (summable_geometric_of_lt_one (inv_nonneg.mpr hR₀.le) (inv_lt_one_of_one_lt₀ hR)).mul_left B, ?_⟩
  intro n s hs
  have hCircle (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) : ‖F (z, s)‖ ≤ B := by
    have hK' : (z, s) ∈ K :=
      ⟨Metric.sphere_subset_closedBall hz, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hs.le)⟩
    exact (hC _ hK').trans (le_max_left _ _)
  have hEst := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR₀ (hDiff s hs) hCircle
  rw [hTaylor n s hs, norm_mul, Complex.norm_natCast] at hEst
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  simpa only [div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm] using hEst

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
