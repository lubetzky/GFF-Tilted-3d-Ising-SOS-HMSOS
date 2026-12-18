-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LowerBranchSeries

import Mathlib.Tactic

/-! # Counting tagged scalar allocations, including a marked unary row -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- An empty child contributes the ordinary factor unless it is selected
for the chronological mark or for the ordinary tag. The two selections
may coincide. Counting those choices costs a polynomial in the arity, and
the tagged and marked activities remain factors at zero. -/
theorem item5_vacuumTaggedAllocation_series_le_of_smallness (e : SourceWord)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (tag variation : ENNReal) :
    let count (r : ℕ) (owner : Fin e.length → Fin (r + 1)) (k p : Fin (r + 1)) :=
      (Finset.univ.filter fun i => i ≠ k ∧ i ≠ p ∧ (subword e owner i).length = 0).card
    (∑' r : ℕ, tag * variation * ENNReal.ofReal
      ((1 / 2 : ℝ) ^ r * lam ^ r *
        ∑ k : Fin (r + 1), ∑ p : Fin (r + 1), ∑ owner : Fin e.length → Fin (r + 1),
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
            δ ^ count r owner k p)) ≤
      tag * variation * (ENNReal.ofReal ((max 1 lam) ^ (e.length + 1)) *
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (e.length + 2) * (1 / 2 : ℝ) ^ r)) := by
  intro count
  rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal _)]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro r
  let d := e.length + 1
  let C : ℝ := (max 1 lam) ^ d
  have hC : 0 ≤ C := by unfold C; positivity
  have hreserve : lam ^ r * δ ^ (r - d) ≤ C := by
    by_cases hr : d ≤ r
    · have he : (lam * δ) ^ (r - d) * lam ^ d = lam ^ r * δ ^ (r - d) := by
        rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hr]
      rw [← he]
      exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ (mul_nonneg hlam hδ) hsmall)
        (pow_nonneg hlam d)).trans_eq (one_mul _)).trans (pow_le_pow_left₀ hlam (le_max_right ..) _)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hr), pow_zero, mul_one]
      exact (pow_le_pow_left₀ hlam (le_max_right 1 lam) _).trans
        (pow_le_pow_right₀ (le_max_left ..) (Nat.le_of_not_ge hr))
  let W (owner : Fin e.length → Fin (r + 1)) :=
    (e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)
  have hpoint (k p : Fin (r + 1)) (owner : Fin e.length → Fin (r + 1)) :
      lam ^ r * (W owner * δ ^ count r owner k p) ≤ C := by
    have hn : r - d ≤ count r owner k p := by
      cases r with
      | zero => simpa only [Nat.zero_sub] using Nat.zero_le (count 0 owner k p)
      | succ r =>
        exact (show (r + 1) - d = r - e.length by unfold d; omega).trans_le
          (item5_emptySiblingCount e owner k p)
    have hw : W owner ≤ 1 := item5_sourceAllocationWeight_le_one e owner
    have hprod : W owner * δ ^ count r owner k p ≤ δ ^ (r - d) :=
      ((mul_le_mul_of_nonneg_right hw (pow_nonneg hδ _)).trans_eq (one_mul _)).trans
        (pow_le_pow_of_le_one hδ hδ₁ hn)
    exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg hlam _)).trans hreserve
  have hs : lam ^ r * (∑ k : Fin (r + 1), ∑ p : Fin (r + 1),
      ∑ owner : Fin e.length → Fin (r + 1), W owner * δ ^ count r owner k p) ≤
      ((r : ℝ) + 1) ^ (e.length + 2) * C := by
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ _k : Fin (r + 1), ∑ _p : Fin (r + 1), ∑ _owner : Fin e.length → Fin (r + 1), C :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun o _ => hpoint k p o
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_add, pow_two]
        ring
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3
