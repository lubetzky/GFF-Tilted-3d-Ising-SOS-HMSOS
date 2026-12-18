-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Absorption of the chart exponential by the long decay

The chart weight `exp(κc sqrt(s D))` of a history of diameter `D ≤ DH τ` costs at most half of the
decay `exp(-a sqrt(s τ))` of a history of length `τ` when `κc sqrt(DH) ≤ a / 2`. This is the
statement of `uvPlaneExit_chartWeight_absorb` (planar exit mass) with a free decay rate `a`;
the proof is the same two-line comparison `sqrt(s D) ≤ sqrt(DH) sqrt(s τ)`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

theorem uvChartExponent_absorb {κc DH D τ s a : ℝ} (hDH : 0 ≤ DH) (hκc : 0 ≤ κc)
    (hD : D ≤ DH * τ) (hs : 0 ≤ s) (ha : κc * Real.sqrt DH ≤ a / 2) :
    Real.exp (κc * Real.sqrt (s * D)) * Real.exp (-(a * Real.sqrt (s * τ))) ≤
      Real.exp (-((a / 2) * Real.sqrt (s * τ))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsD : Real.sqrt (s * D) ≤ Real.sqrt DH * Real.sqrt (s * τ) := by
    rw [← Real.sqrt_mul hDH]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hD hs]
  have h0 : 0 ≤ Real.sqrt (s * τ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsD hκc, mul_le_mul_of_nonneg_right ha h0]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
