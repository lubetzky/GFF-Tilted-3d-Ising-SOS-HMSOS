-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrderSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LowerBranchSeries

/-! # Apply the lower-order arity bound to the original inherited series -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The untouched empty children, after excluding the marked child
and the designated provider of the interaction tag. -/
@[expose] def inheritedOrdinaryCount {m r : ℕ} (owner : Fin (m + 1) → Fin (r + 2))
    (k p : Fin (r + 2)) : ℕ :=
  (Finset.univ.filter fun i => i ≠ k ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0).card

/-- The lower-order arity estimate applies to the actual ordered
allocations of the original cutoff. In the untagged series the extra
slot is chosen to be the marked child. In the tagged series it is the
provider of the required interaction activity. -/
theorem inheritedLowerOrderSeries_le_of_childProducts {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam δ : ℝ) (tag : Bool)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (activity variation : ENNReal)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal)
    (hprod : ∀ r owner k p, (item5AllocationSlots owner k).length < m + 1 →
      (∏ i, B r owner k (if tag then i == p else false) i) ≤
        activity * variation * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner k p)) :
    inheritedLowerOrderSeries word hw lam tag B ≤
      activity * variation * (ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)) := by
  let v r := (1 / 2 : ℝ) ^ r * lam ^ (r + 1)
  let E (r : ℕ) := Equiv.arrowCongr (finCongr hw.symm) (Equiv.refl (Fin (r + 2)))
  let C r (owner : Fin word.length → Fin (r + 2)) k p :=
    (Finset.univ.filter fun i => i ≠ k ∧ i ≠ p ∧ (subword word owner i).length = 0).card
  let T r (owner : Fin word.length → Fin (r + 2)) k p :=
    if (subword word owner k).length < word.length then
      ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
        δ ^ C r owner k p
    else 0
  have hT r owner k p : 0 ≤ T r owner k p := by unfold T; split <;> positivity
  have hV (r : ℕ) : 0 ≤ v r := by unfold v; positivity
  have hterm r owner k (p : Fin (r + 2)) :
      (if (item5AllocationSlots owner k).length < m + 1 then
        (ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
          ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
            lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))) *
          ∏ i, B r owner k (if tag then i == p else false) i
      else 0) ≤ activity * variation * ENNReal.ofReal (v r * T r (E r owner) k p) := by
    by_cases hlt : (item5AllocationSlots owner k).length < m + 1
    · rw [ite_eq_left hlt]
      have hlen (i : Fin (r + 2)) :
          (subword word (E r owner) i).length = (item5AllocationSlots owner i).length := by
        rw [item5_subword_eq_allocationSlots, List.length_map]
        let G : {l : Fin word.length // (E r owner) l = i} ≃ {l : Fin (m + 1) // owner l = i} :=
          (finCongr hw).subtypeEquivOfSubtype (p := fun t => owner t = i)
        have hc := Fintype.card_congr
          (((item5AllocationSlotsEquiv (E r owner) i).trans G).trans (item5AllocationSlotsEquiv owner i).symm)
        exact (Fintype.card_fin _).symm.trans (hc.trans (Fintype.card_fin _))
      have hc : C r (E r owner) k p = inheritedOrdinaryCount owner k p := by
        simp only [C, inheritedOrdinaryCount, hlen]
      have ht : (subword word (E r owner) k).length < word.length := by rw [hlen, hw]; exact hlt
      have hweight : item5InheritedAllocationFactor word (owner ∘ Fin.cast hw) ≤
          (word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word (E r owner) i).length.factorial : ℝ) := by
        have hl' (i : Fin (r + 2)) :
            (subword word (E r owner) i).length =
              (item5AllocationSlots (owner ∘ Fin.cast hw) i).length := by
          change (subword word (owner ∘ Fin.cast hw) i).length = _
          rw [item5_subword_eq_allocationSlots, List.length_map]
        simp only [item5InheritedAllocationFactor, hl']
        exact mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      have hW : 4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
          lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1) ≤ v r := by
        have hden : (1 : ℝ) ≤ (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ r + 1 + 1 by omega))
            (by exact_mod_cast (show 1 ≤ r + 1 by omega))
        have h₄ : (4 : ℝ) / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) ≤ 4 :=
          div_le_self (by norm_num) hden
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₄ (pow_nonneg hlam _)) (by positivity)).trans_eq ?_
        unfold v
        rw [show r + 1 + 1 = r + 2 from rfl, pow_add]
        norm_num
        ring
      refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hweight) (ENNReal.ofReal_le_ofReal hW))
        (hprod r owner k p hlt)).trans_eq ?_
      unfold T
      rw [ite_eq_left ht, hc]
      let P := (word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word (E r owner) i).length.factorial : ℝ)
      have hP : 0 ≤ P := by unfold P; positivity
      rw [ENNReal.ofReal_mul (hV r), ENNReal.ofReal_mul hP]
      unfold P
      ac_rfl
    · exact (ite_eq_right hlt).le.trans zero_le
  have hsum (r : ℕ) :
      (∑ o : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2), ∑ p : Fin (r + 2),
        activity * variation * ENNReal.ofReal (v r * T r (E r o) k p)) =
      activity * variation * ENNReal.ofReal
        (v r * ∑ k : Fin (r + 2), ∑ p : Fin (r + 2), ∑ o, T r o k p) := by
    simp only [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ k : Fin (r + 2), ∑ p : Fin (r + 2),
          ∑ o : Fin word.length → Fin (r + 2), ENNReal.ofReal (v r * T r o k p) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        exact Fintype.sum_equiv (E r) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun o _ => mul_nonneg (hV r) (hT r o k p))]
        apply Finset.sum_congr rfl
        intro k _
        rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
          Finset.sum_nonneg fun o _ => mul_nonneg (hV r) (hT r o k p))]
        exact Finset.sum_congr rfl fun p _ =>
          (ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg (hV r) (hT r o k p))).symm
  unfold inheritedLowerOrderSeries inheritedBranchSeries
  refine le_trans (ENNReal.tsum_le_tsum fun r => ?_)
    (item5_lowerOrderBranch_series_le_of_smallness word lam δ hlam hδ hδ₁ hsmall activity variation)
  simp only [tsum_fintype]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro o _
  apply Finset.sum_le_sum
  intro k _
  by_cases ho : (item5AllocationSlots o k).length < m + 1
  · simp only [ho, ite_true]
    cases tag
    · simp only [Bool.false_eq_true, ite_false]
      have hk := hterm r o k k
      simp only [ho, ite_true, Bool.false_eq_true, ite_false] at hk
      refine hk.trans ?_
      exact Finset.single_le_sum (f := fun p =>
        activity * variation * ENNReal.ofReal (v r * T r (E r o) k p))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    · simp only [ite_true, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => by simpa only [ho, ite_true] using hterm r o k p
  · cases tag <;> simp [ho, Finset.prod_const, Fintype.card_fin]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
