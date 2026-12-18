-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitInheritedBranch

import Mathlib.Tactic

/-! # Short memory after the source and variation births -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_memory_step (γ : ℝ) {j k : ℕ} (hk : k ≤ j) :
    memory γ (j + 1) k = (2 : ℝ) ^ (-γ) * memory γ j k := by
  have hsub : j + 1 - k = (j - k) + 1 := by omega
  unfold memory
  rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Real.rpow_add (by norm_num), mul_comm]

/-- The profile propagates by one quarter-power step, with a single unit
birth at the next shell. -/
theorem item5UnitProfile_succ (k j : ℕ) :
    item5UnitProfile k (j + 1) =
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k j + (if k = j + 1 then 1 else 0) := by
  by_cases hk : k ≤ j
  · have hne : k ≠ j + 1 := by omega
    rw [item5UnitProfile, item5UnitProfile, ite_eq_left (by omega), ite_eq_left hk,
      ite_eq_right hne, add_zero, item5_memory_step _ hk]
  · rcases eq_or_ne k (j + 1) with rfl | hne
    · simp [item5UnitProfile, memory]
    · have hk' : ¬ k ≤ j + 1 := by omega
      simp [item5UnitProfile, hk, hk', hne]

/-- After the variation birth, the product of the live unit profile
and the half-power variation memory propagates at three quarters.
The same relation holds before the unit birth, when both profiles in the
relation vanish. The one shell that creates the unit is handled by its
primitive birth term. -/
theorem item5UnitProfile_mul_memory_succ (k j a : ℕ)
    (ha : a ≤ j) (hk : k ≠ j + 1) :
    item5UnitProfile k (j + 1) * memory (1 / 2) (j + 1) a =
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (item5UnitProfile k j * memory (1 / 2) j a) := by
  rw [item5UnitProfile_succ, ite_eq_right hk, add_zero, item5_memory_step _ ha]
  calc
    _ = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (item5UnitProfile k j * memory (1 / 2) j a) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; norm_num

/-- The ordinary predecessor at shell `j + 1` is controlled by the
half-power memory at that same shell. The ordinary bound measures its
age at `j`, so shifting the index costs a constant factor. -/
theorem item5_memory_pred_threeQuarters_le_half (j a : ℕ) :
    memory (3 / 4) j a ≤ 2 * memory (1 / 2) (j + 1) a := by
  unfold memory
  conv_rhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn : j + 1 - a ≤ j - a + 1 := by omega
  have hr : ((j + 1 - a : ℕ) : ℝ) ≤ ((j - a : ℕ) : ℝ) + 1 := by
    exact_mod_cast hn
  have hnonneg : (0 : ℝ) ≤ ((j - a : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Summing the half-power variation costs at fixed observed shell
gives the contract's quarter-power convolution, with the unit profile
retained as a common factor. -/
theorem item5UnitProfile_mul_activities_le (j k : ℕ) (hk : k ≤ j)
    {aIn : ℝ} {a : ℕ → ℝ} (hIn : 0 ≤ aIn) (ha : ∀ t ≤ j, 0 ≤ a t) :
    item5UnitProfile k j * activities j (1 / 2) aIn a ≤
      memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  rw [item5UnitProfile, ite_eq_left hk]
  apply mul_le_mul_of_nonneg_left _ (by unfold memory; positivity)
  have hm (t : ℕ) : memory (1 / 2) j t ≤ memory (1 / 4) j t := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  unfold activities
  apply add_le_add (mul_le_mul_of_nonneg_left (hm 0) hIn)
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_right (hm t) (ha t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))

end TiltedIsing.Impl.RG.Packet3
