-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryNorm
import Mathlib.Tactic

/-! # Counting at the single-vertex shell order -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The full unary selection count is bounded by the binomial expansion.
It includes the uncontracted choice as well as the self-contractions. -/
theorem jetKernelOneStep_counted_single_le (f : Fin 1 → ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    jetKernelOneStepCountedBranching f A B 1 ≤ 4 * (A + B) ^ f 0 := by
  unfold jetKernelOneStepCountedBranching
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one,
    Fin.prod_univ_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ d ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
      (f 0).choose (d 0) * A ^ d 0 * B ^ (f 0 - d 0) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hCard : (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - d i)) : ℝ) ≤ 1 :=
        by exact_mod_cast jetKernelOneStep_single_assignment_count (fun i => f i - d i)
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hCard
          (show 0 ≤ ((f 0).choose (d 0) : ℝ) * A ^ d 0 * B ^ (f 0 - d 0) by positivity)
    _ = ∑ d ∈ Finset.range (f 0 + 1), (f 0).choose d * A ^ d * B ^ (f 0 - d) := by
      apply Finset.sum_bij (fun d _ => d 0)
      · intro d hd
        exact Fintype.mem_piFinset.mp hd 0
      · intro d _ e _ he
        funext i
        rw [Fin.eq_zero i]
        exact he
      · intro d hd
        exact ⟨fun _ => d, Fintype.mem_piFinset.mpr (fun i => by rwa [Fin.eq_zero i]), rfl⟩
      · intros
        rfl
    _ = _ := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro d _
      ring

end TiltedIsing.Impl.RG
