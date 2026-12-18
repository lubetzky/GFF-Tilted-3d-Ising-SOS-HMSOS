-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledWinding
import Mathlib.Tactic

/-! # The area factor in native word-budget units -/

public section

namespace TiltedIsing.Impl.RG

/-- The area factor in the sourced point cost absorbs the full absolute
chart growth and leaves more than the dyadic half-power. -/
theorem infraredScale_sq_mul_nativeSourceGrowth_le (D : InfraredShellData) (j : ℕ) :
    infraredScale D j ^ 2 * (7 / 3 : ℝ) ^ j ≤
      infraredScale D 0 ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  have h := infraredScale_eq_pow_mul D (Nat.zero_le j)
  simp only [Nat.sub_zero] at h
  have he : infraredScale D j ^ 2 * (7 / 3 : ℝ) ^ j =
      infraredScale D 0 ^ 2 * (7 / 12 : ℝ) ^ j := by
    have hpow : ((2 : ℝ) ^ j) ^ 2 * (7 / 12 : ℝ) ^ j = (7 / 3 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
      norm_num
    rw [h, mul_pow, mul_right_comm, hpow, mul_comm]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hbase : (7 / 12 : ℝ) ≤ 1 / Real.sqrt 2 := by
    have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hh : Real.sqrt (2 : ℝ) ≤ 12 / 7 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    apply (le_div_iff₀ hp).2
    linarith
  calc
    (7 / 12 : ℝ) ^ j ≤ (1 / Real.sqrt 2) ^ j :=
      pow_le_pow_left₀ (by norm_num) hbase _
    _ = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      ring

end TiltedIsing.Impl.RG
