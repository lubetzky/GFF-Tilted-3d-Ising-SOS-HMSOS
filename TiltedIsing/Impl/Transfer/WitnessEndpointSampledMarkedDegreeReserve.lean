-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Uniform degree cost for moving the fields of the marked vertex -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators

private theorem witnessEndpoint_markedSlotCount_mul_pow_le (n : ℕ) :
    (n : ℝ) * (9 / 10 : ℝ) ^ n ≤ 9 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (9 / 10 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.cast_succ, pow_succ, add_mul, one_mul]
    nlinarith only [ih, hpow]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Charging one displacement per field on the
marked vertex preserves the ordinary order bound up to an absolute
factor. The unused degree reserve pays for the number of fields
of that vertex. The bound holds for every input degree and every
positive branching order. -/
theorem witnessEndpoint_sampledCountedBranching_mul_markedDegree_le
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℕ) (root : Fin m)
    (a τ Λ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ)
    (hreserve : a + 4 * τ ≤ 9 / 10) :
    (f root : ℝ) * jetKernelOneStepCountedBranching f a τ Λ ≤
      9 * (4 / ((m : ℝ) * (m - 1 : ℕ)) * Λ ^ (m - 1) * (1 / 2 : ℝ) ^ m) := by
  let t := (9 / 10 : ℝ)
  have ht : 0 < t := by norm_num [t]
  have ht₁ : t ≤ 1 := by norm_num [t]
  have hnew : a / t + 4 * (τ / t) ≤ 1 := by
    rw [← mul_div_assoc, ← add_div, div_le_one ht]
    exact hreserve
  have hscale : jetKernelOneStepCountedBranching f a τ Λ =
      t ^ (∑ i, f i) * jetKernelOneStepCountedBranching f (a / t) (τ / t) Λ := by
    unfold jetKernelOneStepCountedBranching
    rw [mul_left_comm (t ^ (∑ i, f i))]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hle (i : Fin m) : e i ≤ f i :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp he i))
    have hf (i : Fin m) : t ^ f i * (a / t) ^ e i * (τ / t) ^ (f i - e i) =
        a ^ e i * τ ^ (f i - e i) := by
      have hpow : t ^ f i = t ^ e i * t ^ (f i - e i) := by
        rw [← pow_add, Nat.add_sub_of_le (hle i)]
      calc
        _ = (t * (a / t)) ^ e i * (t * (τ / t)) ^ (f i - e i) := by
          rw [hpow, mul_pow, mul_pow]
          ring
        _ = _ := by rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
    rw [← mul_assoc, mul_comm (t ^ (∑ i, f i)), mul_assoc, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    linear_combination -((f i).choose (e i) : ℝ) * hf i
  have hroot : f root ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ root)
  have hfactor : (f root : ℝ) * t ^ (∑ i, f i) ≤ 9 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht₁ hroot) (by positivity)).trans
      (witnessEndpoint_markedSlotCount_mul_pow_le (f root))
  rw [hscale, ← mul_assoc]
  exact mul_le_mul hfactor
    (jetKernelOneStep_counted_branching_reserve f hm (a / t) (τ / t) Λ
      (div_nonneg ha ht.le) (div_nonneg hτ ht.le) hΛ hnew)
    (by unfold jetKernelOneStepCountedBranching; positivity) (by norm_num)

end TiltedIsing.Impl.Transfer
