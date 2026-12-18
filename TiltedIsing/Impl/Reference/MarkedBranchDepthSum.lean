-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedPaths
import Mathlib.Tactic

/-! # Summation over the common ancestor of the two marked paths -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset

/-- The two reserved path factors survive summation over the depth
where the source path and the change path first share an ancestor. -/
theorem two_path_reserve_sum_le (j t k : ℕ) :
    (∑ p ∈ Icc (max t k) j,
      decay (7/8)^(p-t) * decay (7/8)^(p-k) * decay (7/8)^(j-p)) ≤
    (decay (1/8)^(j-t) * decay (5/8)^(j-k)) * (1 - decay (1/8))⁻¹ := by
  let q := decay (1/8)
  have hq : 0 ≤ q := (decay_pos _).le
  have hq1 : q < 1 := decay_lt_one (by norm_num)
  have hPaths : 0 ≤ decay (1/8)^(j-t) * decay (5/8)^(j-k) :=
    mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _)
  calc
    _ = ∑ p ∈ Icc (max t k) j,
        (decay (1/8)^(j-t) * decay (5/8)^(j-k)) *
          (decay (3/4)^(p-t) * decay (1/4)^(p-k) * q^(j-p)) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp
      exact two_path_reserve j p t k hp₂ ((le_max_left ..).trans hp₁)
        ((le_max_right ..).trans hp₁)
    _ ≤ ∑ p ∈ Icc (max t k) j, (decay (1/8)^(j-t) * decay (5/8)^(j-k)) * q^(j-p) := by
      apply sum_le_sum
      intro p _
      have h₁ : decay (3/4)^(p-t) ≤ 1 :=
        pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
      have h₂ : decay (1/4)^(p-k) ≤ 1 :=
        pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
      have h₃ : decay (3/4)^(p-t) * decay (1/4)^(p-k) ≤ 1 := by
        simpa only [one_mul] using mul_le_mul h₁ h₂ (pow_nonneg (decay_pos _).le _) zero_le_one
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pow_nonneg hq _) h₃) hPaths
    _ = (decay (1/8)^(j-t) * decay (5/8)^(j-k)) * ∑ p ∈ Icc (max t k) j, q^(j-p) :=
      (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hPaths
      have hReindex : (∑ p ∈ (Icc (max t k) j).image (j - ·), q^p) =
          ∑ p ∈ Icc (max t k) j, q^(j-p) := by
        apply sum_image
        intro a ha b hb he
        change j - a = j - b at he
        have h₁ := (mem_Icc.mp ha).2
        have h₂ := (mem_Icc.mp hb).2
        omega
      rw [← hReindex, ← tsum_geometric_of_lt_one hq hq1]
      exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun p _ => pow_nonneg hq p)

/-- The carry permits the manuscript's full path rate when the unary
and connected prices are each at most one hundredth. -/
theorem nativeColumnRate_le_decay_sevenEighths {η u b : ℝ}
    (hη : η ≤ 1/1000) (hu : u ≤ 1/100) (hb : b ≤ 1/100)
    (hbase : 0 ≤ 51/100 + u + b) :
    (1 + 12 * η) * (51/100 + u + b) ≤ decay (7/8) := by
  have hPow : (54/100 : ℝ) ^ (8 : ℝ) ≤ decay (7/8) ^ (8 : ℝ) := by
    rw [decay, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h54 := (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 54/100)
    (decay_pos _).le (by norm_num : (0 : ℝ) < 8)).mp hPow
  calc
    _ ≤ (1 + 12 * (1/1000)) * (51/100 + u + b) :=
      mul_le_mul_of_nonneg_right (by linarith) hbase
    _ ≤ 54/100 := by linarith
    _ ≤ _ := h54

end TiltedIsing.Impl.Reference.Packet7R1
