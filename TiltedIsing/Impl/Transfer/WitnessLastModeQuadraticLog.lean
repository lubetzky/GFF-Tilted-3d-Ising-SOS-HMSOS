-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Pointwise quadratic-normalization error at the retained modes -/

public section

namespace TiltedIsing.Impl.Transfer

/-- The logarithm translated by one is 2-Lipschitz on the closed half-unit ball. -/
theorem witnessLog_one_add_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - Complex.log (1 + v)‖ ≤ 2 * ‖u - v‖ := by
  let S := Metric.closedBall (0 : ℂ) (1 / 2)
  have hD (x : ℂ) (hx : x ∈ S) :
      HasDerivAt (fun x => Complex.log (1 + x)) (1 + x)⁻¹ x := by
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    simpa only [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_of_norm_lt_one (hx'.trans_lt (by norm_num)))).comp
        x ((hasDerivAt_id' x).const_add 1)
  have hbound (x : ℂ) (hx : x ∈ S) : ‖(1 + x)⁻¹‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    have htri := norm_add_le (1 + x) (-x)
    rw [add_neg_cancel_right, norm_one, norm_neg] at htri
    have hlower : 1 / 2 ≤ ‖1 + x‖ := by linarith
    rw [norm_inv]
    calc
      ‖1 + x‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlower
      _ = 2 := by norm_num
  exact (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hD x hx).hasDerivWithinAt) hbound (by simpa [S, dist_zero_right] using hv)
    (by simpa [S, dist_zero_right] using hu)

/-- Statement for the zeroth-order estimate of the residual logarithm
in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. Put `u = z_{j+1} χ_j(q)` and
`r = R_ω(q)/(Z_j L_ω(q))`. The principal logs stay in the small-argument
branch. The difference is linear in both small factors in absolute value. -/
theorem witnessLastMode_quadraticLogResidual_le (u r : ℂ)
    (hu : ‖u‖ ≤ 1 / 4) (hr : ‖r‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u / (1 + r)) - Complex.log (1 + u)‖ ≤ 4 * ‖u‖ * ‖r‖ := by
  have htri := norm_add_le (1 + r) (-r)
  rw [add_neg_cancel_right, norm_one, norm_neg] at htri
  have hden : 1 / 2 ≤ ‖1 + r‖ := by linarith
  have hp : 0 < ‖1 + r‖ := lt_of_lt_of_le (by norm_num) hden
  have hn : 1 + r ≠ 0 := norm_pos_iff.mp hp
  have hInv : ‖1 + r‖⁻¹ ≤ 2 := by
    calc
      ‖1 + r‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 2 := by norm_num
  have hfull : ‖u / (1 + r)‖ ≤ 1 / 2 := by
    rw [norm_div, div_eq_mul_inv]
    calc
      ‖u‖ * ‖1 + r‖⁻¹ ≤ (1 / 4) * 2 := mul_le_mul hu hInv (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have he : u / (1 + r) - u = -(u * r) / (1 + r) := by
    field_simp
    ring
  refine (witnessLog_one_add_sub_le hfull (hu.trans (by norm_num))).trans ?_
  rw [he, norm_div, norm_neg, norm_mul, div_eq_mul_inv]
  calc
    2 * (‖u‖ * ‖r‖ * ‖1 + r‖⁻¹) ≤ 2 * (‖u‖ * ‖r‖ * 2) := by gcongr
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
