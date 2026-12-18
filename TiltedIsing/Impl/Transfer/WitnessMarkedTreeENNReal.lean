-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedTreeNumerics
public import Mathlib.Basic.ENNReal.Inv

/-! # Extended nonnegative numerical bound for marked trees -/

public section
namespace TiltedIsing.Impl.Transfer

/-- The numerical marked-tree estimate in the extended nonnegative reals. -/
theorem witnessMarkedTreeENNRealBound_of_rates
    (b m o G u : ℝ) (hb : 0 < b) (hm : 0 < m) (ho : 0 ≤ o)
    (hob : o ≤ b) (hG : 0 ≤ G) (hu : 0 < u) (hsmall : 16 * G * b ≤ u) :
    (ENNReal.ofReal (b / m))⁻¹ *
      ((ENNReal.ofReal o + ENNReal.ofReal (b / m) * ENNReal.ofReal m) /
      (1 - 4 * (ENNReal.ofReal G *
        (ENNReal.ofReal o + ENNReal.ofReal (b / m) * ENNReal.ofReal m) /
        ENNReal.ofReal u))) ≤ ENNReal.ofReal (4 * m) := by
  have hbm : 0 ≤ b / m := div_nonneg hb.le hm.le
  have hn : 0 ≤ o + (b / m) * m := by positivity
  have ht : 0 ≤ 4 * (G * (o + (b / m) * m) / u) := by positivity
  have hd : 0 < 1 - 4 * (G * (o + (b / m) * m) / u) := by
    have hbm' : (b / m) * m = b := div_mul_cancel₀ b hm.ne'
    rw [hbm']
    have hp : G * (o + b) ≤ 2 * G * b := by nlinarith
    have hle : 4 * (G * (o + b) / u) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hu).2
      nlinarith
    linarith
  have h := ENNReal.ofReal_le_ofReal
    (witnessMarkedTreeNumericalBound_of_rates b m o G u hb hm ho hob hG hu hsmall)
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hbm), ENNReal.ofReal_inv_of_pos
    (div_pos hb hm), ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_add ho (mul_nonneg hbm hm.le),
    ENNReal.ofReal_mul hbm, ENNReal.ofReal_sub 1 ht, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
    ENNReal.ofReal_mul hG, ENNReal.ofReal_add ho (mul_nonneg hbm hm.le), ENNReal.ofReal_mul hbm] at h
  norm_num at h ⊢
  exact h

end TiltedIsing.Impl.Transfer
