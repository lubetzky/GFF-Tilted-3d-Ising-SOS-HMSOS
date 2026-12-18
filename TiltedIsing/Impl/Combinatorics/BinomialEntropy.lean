-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic

/-!
# Binomial sums and binary entropy

The finite binomial sum and estimates in this file formalize the entropy bound used in the proof of Lemma 3.4 [`lem:sparse-entropy`].
-/

@[expose] public section

namespace TiltedIsing.Impl

/-- The binomial sum over natural indices `j ≤ δ n`, as in
the proof of Lemma 3.4 [`lem:sparse-entropy`]. The floor makes the real cutoff a finite range. -/
noncomputable def binomialSum (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.floor (δ * (n : ℝ)) + 1), (n.choose j : ℝ)

/-- For `0 < δ ≤ 1/2`, the second term of binary entropy is at most the first. -/
theorem binaryEntropy_le {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    Real.binEntropy δ ≤ 2 * δ * Real.log (δ⁻¹) := by
  let q : ℝ := δ / (1 - δ)
  have hδlt : δ < 1 := lt_of_le_of_lt hδhalf (by norm_num)
  have hcompl : 0 < 1 - δ := by linarith
  have hqpos : 0 < q := div_pos hδ hcompl
  have hqle : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hcompl]
    linarith
  have hδq : δ = q / (1 + q) := by
    dsimp [q]
    field_simp
    ring
  have hcomplq : 1 - δ = 1 / (1 + q) := by
    rw [hδq]
    field_simp
    ring
  have hδinv : δ⁻¹ = (1 + q) / q := by
    rw [hδq]
    field_simp
  have hcomplinv : (1 - δ)⁻¹ = 1 + q := by
    rw [hcomplq]
    field_simp
  have hlogadd : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith)
    linarith
  have hlogq : Real.log q ≤ q - 1 :=
    Real.log_le_sub_one_of_pos hqpos
  have hcore : Real.log (1 + q) ≤ q * (Real.log (1 + q) - Real.log q) := by
    have hleft := mul_le_mul_of_nonneg_left hlogadd (show 0 ≤ 1 - q by linarith)
    have hright := mul_le_mul_of_nonpos_left hlogq (show -q ≤ 0 by linarith)
    nlinarith
  have hterms :
      (1 - δ) * Real.log ((1 - δ)⁻¹) ≤ δ * Real.log (δ⁻¹) := by
    rw [hcomplinv, hδinv, Real.log_div (ne_of_gt (show 0 < 1 + q by linarith))
      (ne_of_gt hqpos)]
    rw [hδq]
    have hcore' := (div_le_div_iff_of_pos_right (show 0 < 1 + q by linarith)).2 hcore
    convert hcore' using 1
    all_goals field_simp
    all_goals ring
  have hbin : Real.binEntropy δ =
      δ * Real.log (δ⁻¹) + (1 - δ) * Real.log ((1 - δ)⁻¹) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Real.negMulLog_def, Real.log_inv]
  rw [hbin]
  nlinarith

/-- The truncated binomial sum is bounded by the exponential of binary entropy. -/
theorem binomialSum_le_exp_entropy (δ : ℝ) (n : ℕ) (hδ : 0 < δ)
    (hδhalf : δ ≤ 1 / 2) :
    binomialSum δ n ≤ Real.exp (Real.binEntropy δ * (n : ℝ)) := by
  let m : ℕ := Nat.floor (δ * (n : ℝ))
  let q : ℝ := δ / (1 - δ)
  have hδlt : δ < 1 := lt_of_le_of_lt hδhalf (by norm_num)
  have hcompl : 0 < 1 - δ := by linarith
  have hqpos : 0 < q := div_pos hδ hcompl
  have hqle : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hcompl]
    linarith
  have hmle : (m : ℝ) ≤ δ * (n : ℝ) := by
    dsimp [m]
    exact Nat.floor_le (show 0 ≤ δ * (n : ℝ) by positivity)
  have hmn : m ≤ n := by
    have hmnR : (m : ℝ) ≤ (n : ℝ) := calc
      (m : ℝ) ≤ δ * (n : ℝ) := hmle
      _ ≤ (n : ℝ) := by nlinarith [hδhalf]
    exact_mod_cast hmnR
  have hweighted :
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * q ^ j) = (1 + q) ^ n := by
    simpa [one_pow, add_comm, mul_comm, mul_left_comm, mul_assoc] using
      (add_pow q (1 : ℝ) n).symm
  have hweightedTrunc :
      (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) * q ^ j) ≤ (1 + q) ^ n := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * q ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
        intro j hj hjnot
        positivity
      _ = (1 + q) ^ n := hweighted
  have hsumWeighted :
      (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ)) * q ^ m ≤
        ∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) * q ^ j := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j ≤ m := by
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqpow : q ^ m ≤ q ^ j := pow_le_pow_of_le_one hqpos.le hqle hjm
    exact mul_le_mul_of_nonneg_left hqpow (Nat.cast_nonneg _)
  have hsumDiv :
      (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ)) ≤
        (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) * q ^ j) / q ^ m :=
    (le_div_iff₀ (pow_pos hqpos m)).2 hsumWeighted
  have hpow (x : ℝ) (hx : 0 < x) (k : ℕ) :
      x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
    rw [← Real.exp_log (pow_pos hx k), Real.log_pow]
  have hEntropy :
      Real.binEntropy δ = Real.log (1 + q) - δ * Real.log q := by
    have hδq : δ = q / (1 + q) := by
      dsimp [q]
      field_simp
      ring
    have hcomplq : 1 - δ = 1 / (1 + q) := by
      rw [hδq]
      field_simp
      ring
    have hδinv : δ⁻¹ = (1 + q) / q := by
      rw [hδq]
      field_simp
    have hcomplinv : (1 - δ)⁻¹ = 1 + q := by
      rw [hcomplq]
      field_simp
    have hbin : Real.binEntropy δ =
        δ * Real.log (δ⁻¹) + (1 - δ) * Real.log ((1 - δ)⁻¹) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [Real.negMulLog_def, Real.log_inv]
    rw [hbin, hδinv, hcomplinv,
      Real.log_div (ne_of_gt (show 0 < 1 + q by linarith)) (ne_of_gt hqpos)]
    ring
  have hexpBound :
      (1 + q) ^ n / q ^ m ≤ Real.exp (Real.binEntropy δ * (n : ℝ)) := by
    rw [hpow (1 + q) (by linarith) n, hpow q hqpos m, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [hEntropy]
    have hmq : (m : ℝ) * Real.log q ≥ δ * (n : ℝ) * Real.log q := by
      exact mul_le_mul_of_nonpos_right hmle (Real.log_nonpos (by linarith) hqle)
    nlinarith
  calc
    binomialSum δ n = ∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) := by
      simp [binomialSum, m]
    _ ≤ (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) * q ^ j) / q ^ m := hsumDiv
    _ ≤ (1 + q) ^ n / q ^ m := by
      exact div_le_div_of_nonneg_right hweightedTrunc (pow_nonneg hqpos.le _)
    _ ≤ Real.exp (Real.binEntropy δ * (n : ℝ)) := hexpBound

/-- The binomial entropy estimate from the proof of Lemma 3.4 [`lem:sparse-entropy`]. -/
theorem binomialEntropyBound (δ : ℝ) (n : ℕ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    binomialSum δ n ≤ Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) := by
  calc
    binomialSum δ n ≤ Real.exp (Real.binEntropy δ * (n : ℝ)) :=
      binomialSum_le_exp_entropy δ n hδ hδhalf
    _ ≤ Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (binaryEntropy_le hδ hδhalf) (Nat.cast_nonneg n)

end TiltedIsing.Impl
