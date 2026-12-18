-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentMemory
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Summing the receiving scales of the original projection mark -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG

/-- For a single source at k the receiving-scale gain pays the sum over
all receivers from k to j at the full 3/4 short-memory exponent. The
quadratic gain stays at the producer's radius. -/
theorem preparedParentProjection_receivingMemory_le (j k : ℕ) :
    (∑ l ∈ Finset.range (j - k + 1),
      Packet3.memory (3 / 4) j (k + l) * (radius k ^ 2 * (radius (k + l) / radius k))) ≤
      (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ *
        (Packet3.memory (3 / 4) j k * radius k ^ 2) := by
  let a : ℝ := 1 / 2
  let b : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := by
    have he : a = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]
      exact one_div 2
    rw [he]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hmem (l : ℕ) : Packet3.memory (3 / 4) j l = b ^ (j - l) := by
    unfold Packet3.memory b
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hr (l : ℕ) : radius (k + l) / radius k = a ^ l := by
    simp only [radius, a, one_div, inv_pow, pow_add]
    field_simp
  let J := j - k
  have hsum :
      (∑ l ∈ Finset.range (J + 1), b ^ (J - l) * a ^ l) ≤ (1 - a / b)⁻¹ * b ^ J := by
    rw [← Finset.sum_range_reflect (fun l => b ^ (J - l) * a ^ l) (J + 1)]
    refine (Finset.sum_congr rfl fun l hl => ?_).le.trans (criticalBeta_memory_sum_le ha hb hab J)
    have hl' := Finset.mem_range.mp hl
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega), mul_comm]
  calc
    _ = radius k ^ 2 * (∑ l ∈ Finset.range (J + 1), b ^ (J - l) * a ^ l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [hmem, hr, show j - (k + l) = J - l by dsimp only [J]; omega]
      ring
    _ ≤ radius k ^ 2 * ((1 - a / b)⁻¹ * b ^ J) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by rw [hmem]; ring

/-- The upper endpoint, inner lines, and all possible receiving scales
of inner projection marks fit the same weight, with a constant chosen
before the depth. This inequality is for the scale weights after the
per-tree marked masses have been charged. -/
theorem preparedParentDefectMemory_withProjection_le (j : ℕ) :
    Packet3.memory (3 / 4) j 0 +
        (∑ k ∈ Finset.range (j + 1), if k = 0 then 0 else
          Packet3.memory (3 / 4) j k * radius k ^ 2 +
            ∑ l ∈ Finset.range (j - k + 1),
              Packet3.memory (3 / 4) j (k + l) *
                (radius k ^ 2 * (radius (k + l) / radius k))) ≤
      (1 + (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹) *
        preparedParentDefectMemory j := by
  let C : ℝ := (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹
  have hb : 0 < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hab : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; exact one_div 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hC : 0 ≤ C := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hb).2 hab).le)
  unfold preparedParentDefectMemory
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · exact le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) (by linarith)
  · apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = 0
    · simp [hk]
    · simp only [ite_eq_right hk]
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (preparedParentProjection_receivingMemory_le j k)

end TiltedIsing.Impl.Reference.GMT17NativeShell
