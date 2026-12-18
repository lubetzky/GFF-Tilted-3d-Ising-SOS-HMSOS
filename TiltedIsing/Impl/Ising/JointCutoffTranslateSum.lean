-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # Summation of exponential errors over the admissible translates

This module contains the elementary summation used in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]
(the sums over the shifts `k`): at most two translates share the index `j_k = min (k - lo) (hi - k)`,
so an error bounded by `B e^{-γ j_k}` sums to at most `2B/(1 - e^{-γ})`.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open scoped BigOperators

/-- Geometric bound for the left indices of an injective family of integers in an interval. -/
theorem sum_exp_neg_index_le {ι : Type*} [Fintype ι] (val : ι → ℤ)
    (hinj : Function.Injective val) (base : ℤ) (hbase : ∀ i, base ≤ val i)
    (γ : ℝ) (hγ : 0 < γ) :
    ∑ i : ι, Real.exp (-γ * ((val i - base : ℤ) : ℝ)) ≤ 1 / (1 - Real.exp (-γ)) := by
  classical
  let r : ℝ := Real.exp (-γ)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    linarith
  let idx : ι → ℕ := fun i => (val i - base).toNat
  have hidx : Function.Injective idx := by
    intro a b hab
    apply hinj
    have ha : 0 ≤ val a - base := by have := hbase a; omega
    have hb : 0 ≤ val b - base := by have := hbase b; omega
    have : ((idx a : ℕ) : ℤ) = ((idx b : ℕ) : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) hab
    simp only [idx] at this
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at this
    omega
  have hterm (i : ι) : Real.exp (-γ * ((val i - base : ℤ) : ℝ)) = r ^ (idx i) := by
    have ha : 0 ≤ val i - base := by have := hbase i; omega
    have : ((val i - base : ℤ) : ℝ) = ((idx i : ℕ) : ℝ) := by
      simp only [idx]
      exact_mod_cast (Int.toNat_of_nonneg ha).symm
    rw [this]
    simp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    ∑ i : ι, Real.exp (-γ * ((val i - base : ℤ) : ℝ)) = ∑ i : ι, r ^ (idx i) :=
      Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ t ∈ Finset.univ.image idx, r ^ t := by
      rw [Finset.sum_image (fun a _ b _ h => hidx h)]
    _ ≤ ∑' t : ℕ, r ^ t :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun t _ => pow_nonneg hr0 t)
    _ = 1 / (1 - Real.exp (-γ)) := by
      rw [tsum_geometric_of_lt_one hr0 hr1]
      simp [r]

/-- **Summation over the admissible translates.** If the error of the `k`-th translate is at most
`B e^{-γ j_k}`, with `j_k = min (k - lo) (hi - k)`, then the total error is at most
`2B/(1 - e^{-γ})`; the bound is uniform in the interval (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem sum_exp_neg_translateIndex_le {ι : Type*} [Fintype ι] (val : ι → ℤ)
    (hinj : Function.Injective val) (lo hi : ℤ) (hrange : ∀ i, lo ≤ val i ∧ val i ≤ hi)
    (γ B : ℝ) (hγ : 0 < γ) (hB : 0 ≤ B) (f : ι → ℝ)
    (hf : ∀ i, f i ≤ B * Real.exp (-γ * ((min (val i - lo) (hi - val i) : ℤ) : ℝ)))
    (_hf0 : ∀ i, 0 ≤ f i) :
    ∑ i : ι, f i ≤ 2 * B / (1 - Real.exp (-γ)) := by
  classical
  have hr1 : 0 < 1 - Real.exp (-γ) := by
    have : Real.exp (-γ) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hleft := sum_exp_neg_index_le val hinj lo (fun i => (hrange i).1) γ hγ
  have hright := sum_exp_neg_index_le (fun i => -val i) (fun a b h => hinj (neg_injective h))
    (-hi) (fun i => by have := (hrange i).2; omega) γ hγ
  have hpoint (i : ι) : f i ≤ B * (Real.exp (-γ * ((val i - lo : ℤ) : ℝ)) +
      Real.exp (-γ * ((-val i - -hi : ℤ) : ℝ))) := by
    refine (hf i).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hr : (-val i - -hi : ℤ) = hi - val i := by ring
    rw [hr]
    rcases le_total (val i - lo) (hi - val i) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  calc
    ∑ i : ι, f i ≤ ∑ i : ι, B * (Real.exp (-γ * ((val i - lo : ℤ) : ℝ)) +
        Real.exp (-γ * ((-val i - -hi : ℤ) : ℝ))) := Finset.sum_le_sum fun i _ => hpoint i
    _ = B * ((∑ i : ι, Real.exp (-γ * ((val i - lo : ℤ) : ℝ))) +
        ∑ i : ι, Real.exp (-γ * ((-val i - -hi : ℤ) : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ B * (1 / (1 - Real.exp (-γ)) + 1 / (1 - Real.exp (-γ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hleft hright) hB
    _ = 2 * B / (1 - Real.exp (-γ)) := by field_simp; ring

end TiltedIsing.Impl.Ising

end
