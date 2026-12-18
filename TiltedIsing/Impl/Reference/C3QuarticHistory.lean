-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Restoring the prescribed quartic prefix from the flat history -/

public section

namespace TiltedIsing.Impl.Reference

/-- Summing the history weights before the increments changes their
prefactor by at most the mass of the geometric series (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3_historySum_le_incrementSum (q : ℕ → ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (j : ℕ) :
    (∑ k ∈ Finset.range j, b ^ (j-k) * ‖q j - q k‖) ≤
      (1 - b)⁻¹ * ∑ k ∈ Finset.range j, b ^ (j-k) * ‖q (k+1) - q k‖ := by
  let B := (1 - b)⁻¹
  have hgeo (j : ℕ) : (∑ k ∈ Finset.range (j+1), b ^ (j-k)) ≤ B := by
    have hsum := (summable_geometric_of_lt_one hb hb').sum_le_tsum (Finset.range (j+1))
      (fun k _ => pow_nonneg hb k)
    rw [tsum_geometric_of_lt_one hb hb', ← Finset.sum_range_reflect (fun k => b^k),
      Nat.add_sub_cancel] at hsum
    exact hsum
  induction j with
  | zero => simp
  | succ j ih =>
    let I := ‖q (j+1) - q j‖
    have hp (k : ℕ) (hk : k ∈ Finset.range j) : b ^ (j+1-k) = b * b ^ (j-k) := by
      have hkj := Finset.mem_range.mp hk
      rw [show j + 1 - k = j - k + 1 by omega, pow_succ, mul_comm]
    simp only [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    calc
      _ ≤ (∑ k ∈ Finset.range j, b ^ (j+1-k) * (‖q j - q k‖ + I)) + b * I := by
        refine add_le_add (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb _)) le_rfl
        rw [← show (q (j+1) - q j) + (q j - q k) = q (j+1) - q k by abel, add_comm]
        exact norm_add_le _ _
      _ = b * (∑ k ∈ Finset.range j, b ^ (j-k) * ‖q j - q k‖) +
          b * I * ∑ k ∈ Finset.range (j+1), b ^ (j-k) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        conv_rhs => rw [mul_add, mul_one, ← add_assoc]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hp k hk]
        ring
      _ ≤ b * (B * ∑ k ∈ Finset.range j, b ^ (j-k) * ‖q (k+1) - q k‖) + b * I * B :=
        add_le_add (mul_le_mul_of_nonneg_left ih hb)
          (mul_le_mul_of_nonneg_left (hgeo j) (mul_nonneg hb (norm_nonneg _)))
      _ = _ := by
        change _ = B * ((∑ k ∈ Finset.range j, b ^ (j+1-k) * ‖q (k+1) - q k‖) + b * I)
        have heq : (∑ k ∈ Finset.range j, b ^ (j+1-k) * ‖q (k+1) - q k‖) =
            b * ∑ k ∈ Finset.range j, b ^ (j-k) * ‖q (k+1) - q k‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hp k hk, mul_assoc]
        rw [heq]
        ring

end TiltedIsing.Impl.Reference
