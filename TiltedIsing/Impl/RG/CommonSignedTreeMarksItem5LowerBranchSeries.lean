-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress
import Mathlib.Tactic

/-! # Sum the lower-order allocations of the inherited branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Every child outside the marked and tagged slots that receives no
sources contributes one ordinary activity. The nonempty children are
counted by the ordered source occurrences, including repeated edges. -/
theorem item5_emptySiblingCount {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin (r + 2)) (marked tagged : Fin (r + 2)) :
    r - e.length ≤ (Finset.univ.filter fun i =>
      i ≠ marked ∧ i ≠ tagged ∧ (subword e owner i).length = 0).card := by
  let U : Finset (Fin (r + 2)) := Finset.univ.image owner
  let T : Finset (Fin (r + 2)) := insert marked (insert tagged U)
  let S : Finset (Fin (r + 2)) := Finset.univ.filter fun i =>
    i ≠ marked ∧ i ≠ tagged ∧ (subword e owner i).length = 0
  have hU : U.card ≤ e.length :=
    Finset.card_image_le.trans_eq (by simp)
  have hT : T.card ≤ e.length + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hU)))
  have hs : Finset.univ \ T ⊆ S := by
    intro i hi
    have hn : i ∉ T := (Finset.mem_sdiff.mp hi).2
    simp only [T, Finset.mem_insert, not_or] at hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1, hn.2.1, ?_⟩
    have hempty : IsEmpty {k : Fin e.length // owner k = i} := ⟨fun k =>
      hn.2.2 (Finset.mem_image.mpr ⟨k.val, Finset.mem_univ _, k.property⟩)⟩
    calc
      (subword e owner i).length = Fintype.card {k : Fin e.length // owner k = i} :=
        (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5SubwordSlotEquiv e owner i))
      _ = 0 := Fintype.card_eq_zero_iff.mpr hempty
  have hc := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at hc
  change r - e.length ≤ S.card
  omega

private theorem allocation_ordinary_reserve_of_smallness (r m : ℕ) (lam δ : ℝ)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hsmall : lam * δ ≤ 1) :
    lam ^ (r + 1) * δ ^ (r - m) ≤ (max 1 lam) ^ (m + 1) := by
  by_cases hr : m ≤ r
  · have hpow : r + 1 = (r - m) + (m + 1) := by omega
    rw [hpow, pow_add, mul_assoc, mul_comm (lam ^ (m + 1)), ← mul_assoc, ← mul_pow]
    exact (mul_le_of_le_one_left (pow_nonneg hlam _) (pow_le_one₀ (mul_nonneg hlam hδ) hsmall)).trans
      (pow_le_pow_left₀ hlam (le_max_right _ _) _)
  · have hn : r - m = 0 := by omega
    rw [hn, pow_zero, mul_one]
    refine (pow_le_pow_left₀ hlam (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))

/-- The lower-order allocation series pays a fixed polynomial in
arity. Only the two distinguished slots and the sourced siblings can
skip an ordinary activity. The tag and the marked activity multiply
the whole series, including when one of them vanishes. -/
theorem item5_lowerOrderBranch_series_le_of_smallness (e : SourceWord) (lam δ : ℝ)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (activity variation : ENNReal) :
    let count (r : ℕ) (owner : Fin e.length → Fin (r + 2)) (k p : Fin (r + 2)) :=
      (Finset.univ.filter fun i => i ≠ k ∧ i ≠ p ∧ (subword e owner i).length = 0).card
    (∑' r : ℕ, activity * variation * ENNReal.ofReal
      ((1 / 2 : ℝ) ^ r * lam ^ (r + 1) *
        ∑ k : Fin (r + 2), ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
          if (subword e owner k).length < e.length then
            ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
              δ ^ count r owner k p
          else 0)) ≤
      activity * variation * (ENNReal.ofReal ((max 1 lam) ^ (e.length + 1)) *
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 2) * (1 / 2 : ℝ) ^ r)) := by
  intro count
  rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal _)]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro r
  let C : ℝ := (max 1 lam) ^ (e.length + 1)
  rw [← ENNReal.ofReal_mul (show 0 ≤ C by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  have herr (k p : Fin (r + 2)) (owner : Fin e.length → Fin (r + 2)) :
      lam ^ (r + 1) * (if (subword e owner k).length < e.length then
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
            δ ^ count r owner k p
        else 0) ≤ C := by
    split
    · have hs := item5_emptySiblingCount e owner k p
      have hw := item5_sourceAllocationWeight_le_one e owner
      have hd := pow_le_pow_of_le_one hδ hδ₁ hs
      have hrow : ((e.length.factorial : ℝ)⁻¹ *
          ∏ i, ((subword e owner i).length.factorial : ℝ)) *
          δ ^ count r owner k p ≤ δ ^ (r - e.length) :=
        ((mul_le_mul_of_nonneg_right hw (pow_nonneg hδ _)).trans_eq (one_mul _)).trans hd
      exact (mul_le_mul_of_nonneg_left hrow (pow_nonneg hlam _)).trans
        (allocation_ordinary_reserve_of_smallness r e.length lam δ hlam hδ hsmall)
    · rw [mul_zero]
      positivity
  have hcount : (∑ k : Fin (r + 2), ∑ p : Fin (r + 2),
      ∑ _ : Fin e.length → Fin (r + 2), C) = ((r : ℝ) + 2) ^ (e.length + 2) * C := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_two]
    ring
  have hsum : lam ^ (r + 1) *
      (∑ k : Fin (r + 2), ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
        if (subword e owner k).length < e.length then
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
            δ ^ count r owner k p
        else 0) ≤ ((r : ℝ) + 2) ^ (e.length + 2) * C := by
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun owner _ => herr k p owner).trans_eq hcount
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3
