-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedDegree
import Mathlib.Tactic

/-! # Sum the ordered source allocations of a covariance birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At a line or cofactor birth only the tagged child can omit the ordinary
activity among the empty children. Every other exemption uses one slot
of the ordered source word. -/
theorem item5_covarianceBirth_emptyChildCount {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin (r + 2)) (tagged : Fin (r + 2)) :
    r + 1 - e.length ≤ (Finset.univ.filter fun i =>
      i ≠ tagged ∧ (subword e owner i).length = 0).card := by
  let occupied : Finset (Fin (r + 2)) := Finset.univ.image owner
  let exempt := insert tagged occupied
  have hoccupied : occupied.card ≤ e.length :=
    Finset.card_image_le.trans_eq (by simp)
  have hexempt : exempt.card ≤ e.length + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hoccupied)
  have hsubset : Finset.univ \ exempt ⊆ Finset.univ.filter (fun i =>
      i ≠ tagged ∧ (subword e owner i).length = 0) := by
    intro i hi
    have hnot := (Finset.mem_sdiff.mp hi).2
    simp only [exempt, Finset.mem_insert, not_or] at hnot
    have hEmpty : IsEmpty {k : Fin e.length // owner k = i} := ⟨fun k =>
      hnot.2 (Finset.mem_image.mpr ⟨k.val, Finset.mem_univ _, k.property⟩)⟩
    have hcard : (subword e owner i).length = Fintype.card {k : Fin e.length // owner k = i} :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5SubwordSlotEquiv e owner i))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1, hcard.trans (Fintype.card_eq_zero_iff.mpr hEmpty)⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ exempt), Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem covarianceBirth_ordinaryReserve (r m : ℕ) (lam δ : ℝ)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hsmall : lam * δ ≤ 1) :
    lam ^ (r + 1) * δ ^ (r + 1 - m) ≤ (max 1 lam) ^ m := by
  by_cases hr : m ≤ r + 1
  · have hpow : r + 1 = (r + 1 - m) + m := by omega
    calc
      _ = (lam * δ) ^ (r + 1 - m) * lam ^ m := by
        conv_lhs => arg 1; rw [hpow, pow_add]
        rw [mul_pow]
        ac_rfl
      _ ≤ lam ^ m := mul_le_of_le_one_left (pow_nonneg hlam _)
        (pow_le_one₀ (mul_nonneg hlam hδ) hsmall)
      _ ≤ _ := pow_le_pow_left₀ hlam (le_max_right ..) _
  · rw [show r + 1 - m = 0 by omega, pow_zero, mul_one]
    exact (pow_le_pow_left₀ hlam (le_max_right 1 lam) _).trans
      (pow_le_pow_right₀ (le_max_left 1 lam) (by omega))

/-- The projected Taylor allocations and the distinct choice of the
tagged child are summable after the line and residual-entry degree
charges. The interaction and variation weights multiply the whole
bound, including at zero activity and at zero variation. -/
theorem item5_covarianceBirth_allocationSeries_le_of_smallness (e : SourceWord)
    (lam δ : ℝ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (activity variation : ENNReal) :
    let count (r : ℕ) (owner : Fin e.length → Fin (r + 2)) (p : Fin (r + 2)) :=
      (Finset.univ.filter fun i => i ≠ p ∧ (subword e owner i).length = 0).card
    (∑' r : ℕ, activity * variation * ENNReal.ofReal
      ((1 / 2 : ℝ) ^ r * lam ^ (r + 1) *
        ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
            δ ^ count r owner p)) ≤
      activity * variation * (ENNReal.ofReal ((max 1 lam) ^ e.length) *
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r)) := by
  intro count
  rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal _)]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro r
  let C : ℝ := (max 1 lam) ^ e.length
  rw [← ENNReal.ofReal_mul (show 0 ≤ C by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  have hrow (p : Fin (r + 2)) (owner : Fin e.length → Fin (r + 2)) :
      lam ^ (r + 1) *
        (((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
          δ ^ count r owner p) ≤ C := by
    have hpow := pow_le_pow_of_le_one hδ hδ₁ (item5_covarianceBirth_emptyChildCount e owner p)
    have hweight := item5_sourceAllocationWeight_le_one e owner
    calc
      _ ≤ lam ^ (r + 1) * δ ^ (r + 1 - e.length) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlam _)
        exact ((mul_le_mul_of_nonneg_right hweight (pow_nonneg hδ _)).trans_eq (one_mul _)).trans hpow
      _ ≤ C := covarianceBirth_ordinaryReserve r e.length lam δ hlam hδ hsmall
  have hsum : lam ^ (r + 1) *
      (∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
        ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
          δ ^ count r owner p) ≤ ((r : ℝ) + 2) ^ (e.length + 1) * C := by
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun owner _ => hrow p owner).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, pow_succ]
    ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- The scalar allocation bound for either type of covariance birth has
a finite constant at each source order. -/
theorem item5_covarianceBirth_allocationConstant_lt_top (m : ℕ) :
    (∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 1) * (1 / 2 : ℝ) ^ r)) < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal ?_)
    (Env.allocationArity_tsum_lt_top m)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) r] : 1 ≤ (r : ℝ) + 2)
    (Nat.le_succ _)) (by positivity)

/-- The original line and residual-entry choices at one BBF history
share a quadratic degree payment. This constant precedes the arity,
the source order and the cutoff. -/
theorem item5_covarianceBirth_markCount_paid_by_degree_reserve {b b' : ℝ}
    (hb : 0 < b) (hbb' : b < b') :
    ∃ C : ℝ, 0 < C ∧ ∀ {r q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a),
      let k := h.1.val.toList.length
      ((Fintype.card (Fin k ⊕ (Fin (q - k) × Fin (q - k)))) : ℝ) * b ^ (q + q + n) ≤
        C * b' ^ (q + q + n) := by
  obtain ⟨C, hC, hreserve⟩ := item4_polynomial_paid_by_degree_reserve 2 hb hbb'
  refine ⟨C, hC, ?_⟩
  intro r q n a h k
  have ht := renormalizedVertexBBF_residual_degree h.1.property h.2.val
  have hk : k ≤ q := ht.1.trans_le ht.2.1
  have hqk : q - k ≤ q := Nat.sub_le ..
  have hcount : Fintype.card (Fin k ⊕ (Fin (q - k) × Fin (q - k))) ≤ (q + q + n + 1) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hres := Nat.mul_le_mul hqk hqk
    have hquad : q + q * q ≤ (q + 1) ^ 2 := by
      rw [pow_two, Nat.add_mul, Nat.mul_add]
      omega
    exact (Nat.add_le_add hk hres).trans (hquad.trans
      (Nat.pow_le_pow_left (by omega) 2))
  have hc : ((Fintype.card (Fin k ⊕ (Fin (q - k) × Fin (q - k)))) : ℝ) ≤
      (((q + q + n : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hb.le _)).trans (hreserve _)

end TiltedIsing.Impl.RG.Packet3
