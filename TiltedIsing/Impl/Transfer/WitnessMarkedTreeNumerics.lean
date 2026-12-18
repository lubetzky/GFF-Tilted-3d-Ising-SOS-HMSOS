-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Numerical bound for a marked rooted-tree series -/

public section

namespace TiltedIsing.Impl.Transfer

/-- If the ordinary rate is at most `b`, choosing the marked activity radius
`b / m` makes the rooted-tree bound at most `4m`. This is the numerical
step after the ordinary and marked rates have been established; it does not
establish those rates. -/
theorem witnessMarkedTreeNumericalBound_of_rates
    (b m o G u : ℝ) (hb : 0 < b) (hm : 0 < m) (ho : 0 ≤ o)
    (hob : o ≤ b) (hG : 0 ≤ G) (hu : 0 < u) (hsmall : 16 * G * b ≤ u) :
    (b / m)⁻¹ * ((o + (b / m) * m) /
      (1 - 4 * (G * (o + (b / m) * m) / u))) ≤ 4 * m := by
  have hbm : (b / m) * m = b := div_mul_cancel₀ b hm.ne'
  have hden : (1 / 2 : ℝ) ≤ 1 - 4 * (G * (o + (b / m) * m) / u) := by
    rw [hbm]
    have hprod : G * (o + b) ≤ 2 * G * b := by nlinarith
    have hle : 4 * (G * (o + b) / u) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hu).2
      nlinarith
    linarith
  have hdenpos : 0 < 1 - 4 * (G * (o + (b / m) * m) / u) := by linarith
  have hnum : o + (b / m) * m ≤ 2 * b := by rw [hbm]; linarith
  have hfrac : (o + (b / m) * m) /
      (1 - 4 * (G * (o + (b / m) * m) / u)) ≤ 4 * b := by
    apply (div_le_iff₀ hdenpos).2
    nlinarith
  calc
    (b / m)⁻¹ * ((o + (b / m) * m) /
        (1 - 4 * (G * (o + (b / m) * m) / u))) ≤ (b / m)⁻¹ * (4 * b) :=
      mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (div_nonneg hb.le hm.le))
    _ = 4 * m := by field_simp

end TiltedIsing.Impl.Transfer
