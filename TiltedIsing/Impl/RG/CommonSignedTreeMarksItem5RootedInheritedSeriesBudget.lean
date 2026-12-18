-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedLowerOrder

/-! # Activity and source-growth products in the inherited branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The lower-order product pays the marked and tagged activities once.
All allocated source growth combines to the parent order. The finitely
many marked, tagged or sourced children use a coefficient depending on
source order, and the other children keep their ordinary activity. -/
theorem inheritedAllocatedProduct_le_of_childActivities {m r : ℕ}
    (word : SourceWord) (hw : word.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 2)) (k p : Fin (r + 2)) (tag : Bool)
    (δ : ℝ) (K G q d : ENNReal) (hK : 1 ≤ K) (B : Bool → Fin (r + 2) → ENNReal)
    (hB : ∀ i, B (if tag then i == p else false) i ≤
      (if i = k then d else 1) * (if tag = true ∧ i = p then q else 1) *
        G ^ (item5AllocationSlots owner i).length *
      (if i ≠ k ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0
        then ENNReal.ofReal δ else K)) :
    (∏ i, B (if tag then i == p else false) i) ≤
      (if tag then q else 1) * (d * G ^ (m + 1) * K ^ (m + 3)) *
        ENNReal.ofReal δ ^ inheritedOrdinaryCount owner k p := by
  let e := owner ∘ Fin.cast hw
  let l i := (item5AllocationSlots owner i).length
  let pred i := i ≠ k ∧ i ≠ p ∧ l i = 0
  let U : Finset (Fin (r + 2)) := Finset.univ.filter pred
  let V : Finset (Fin (r + 2)) := Finset.univ.filter fun i => ¬ pred i
  have hl (i : Fin (r + 2)) : (subword word e i).length = l i := by
    rw [item5_subword_eq_allocationSlots, List.length_map]
    let E : {a : Fin word.length // e a = i} ≃ {a : Fin (m + 1) // owner a = i} :=
      (finCongr hw).subtypeEquivOfSubtype (p := fun a => owner a = i)
    have he := Fintype.card_congr
      (((item5AllocationSlotsEquiv e i).trans E).trans (item5AllocationSlotsEquiv owner i).symm)
    exact (Fintype.card_fin _).symm.trans (he.trans (Fintype.card_fin _))
  have hlen : (∑ i, l i) = m + 1 := by
    simp_rw [← hl]
    exact (item5_sum_subword_length word e).trans hw
  have hcount : r - (m + 1) ≤ U.card := by
    have hc := item5_emptySiblingCount word e k p
    simpa only [hw, hl, U, pred] using hc
  have hUV : U.card + V.card = r + 2 := by
    simpa only [U, V, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (r + 2)))) pred
  have hv : V.card ≤ m + 3 := by omega
  have hm : (∏ i : Fin (r + 2), if i = k then d else 1) = d := by
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _) (fun i _ hi => ite_eq_right hi), ite_eq_left rfl]
  have ht : (∏ i : Fin (r + 2), if tag = true ∧ i = p then q else 1) = (if tag then q else 1) := by
    cases tag
    · simp
    · simp only [true_and, ite_true]
      rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ _) (fun i _ hi => ite_eq_right hi), ite_eq_left rfl]
  have hc : (∏ i : Fin (r + 2), if pred i then ENNReal.ofReal δ else K) =
      ENNReal.ofReal δ ^ U.card * K ^ V.card := by
    rw [Finset.prod_ite (fun _ => ENNReal.ofReal δ) (fun _ => K), Finset.prod_const, Finset.prod_const]
  refine (Finset.prod_le_prod (fun i _ => hB i)).trans ?_
  change (∏ i, (if i = k then d else 1) * (if tag = true ∧ i = p then q else 1) *
      G ^ l i * (if pred i then ENNReal.ofReal δ else K)) ≤ _
  simp only [Finset.prod_mul_distrib, hm, ht, Finset.prod_pow_eq_pow_sum, hlen, hc]
  have hKpow : K ^ V.card ≤ K ^ (m + 3) := pow_le_pow_right₀ hK hv
  let Q := if tag then q else 1
  let W := G ^ (m + 1)
  let x := ENNReal.ofReal δ ^ U.card
  rw [← show U.card = inheritedOrdinaryCount owner k p from rfl]
  change d * Q * W * (x * K ^ V.card) ≤ Q * (d * W * K ^ (m + 3)) * x
  calc
    _ = (Q * d * W * x) * K ^ V.card := by ac_rfl
    _ ≤ (Q * d * W * x) * K ^ (m + 3) := mul_le_mul_right hKpow _
    _ = _ := by ac_rfl

/-- Sum both source-order parts on the original inherited numerical
series. The full order keeps its linear ordinary sibling gain and the
lower-order part only pays an order-dependent constant. -/
theorem inheritedBranchSeries_le_of_activityArrays {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam δ E ET : ℝ) (tag : Bool)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : lam * δ ≤ 1) (K G q d : ENNReal) (hK : 1 ≤ K)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal)
    (hfull : ∀ r owner k i, (item5AllocationSlots owner k).length = m + 1 →
      B r owner k false i ≤ (if i = k then d * G ^ (m + 1) * ENNReal.ofReal E else ENNReal.ofReal δ) ∧
      B r owner k true i ≤ q * (if i = k then d * G ^ (m + 1) * ENNReal.ofReal ET else 1))
    (hlower : ∀ r owner k p i, (item5AllocationSlots owner k).length < m + 1 →
      B r owner k (if tag then i == p else false) i ≤
      (if i = k then d else 1) * (if tag = true ∧ i = p then q else 1) *
        G ^ (item5AllocationSlots owner i).length *
      (if i ≠ k ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0
        then ENNReal.ofReal δ else K)) :
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    inheritedBranchSeries word hw lam tag B ≤
      (if tag then q else 1) * (d * G ^ (m + 1)) *
        ((if tag then ENNReal.ofReal (2 * lam * (δ * ET + E))
          else ENNReal.ofReal (2 * lam * δ * E)) + K ^ (m + 3) * S) := by
  intro S
  obtain ⟨hf, hft⟩ := inheritedFullOrderSeries_le_of_childActivities word hw lam δ E ET
    q (d * G ^ (m + 1)) hlam hδ hE hET hsmall B hfull
  have hlt := inheritedLowerOrderSeries_le_of_childProducts word hw lam δ tag hlam hδ hδ₁ hsmall
    (if tag then q else 1) (d * G ^ (m + 1) * K ^ (m + 3)) B (fun r owner k p hk =>
      (inheritedAllocatedProduct_le_of_childActivities word hw owner k p tag δ K G q d hK
        (B r owner k) (fun i => hlower r owner k p i hk)).trans_eq
          (by rw [ENNReal.ofReal_pow hδ]))
  rw [inheritedBranchSeries_eq_full_add_lower]
  by_cases h : tag = true
  · subst tag
    exact (add_le_add hft hlt).trans_eq (by simp only [ite_true, mul_add]; unfold S; ac_rfl)
  · have hf' : tag = false := by cases tag <;> simp_all
    subst tag
    exact (add_le_add hf hlt).trans_eq (by simp only [Bool.false_eq_true, ite_false, one_mul, mul_add]; unfold S; ac_rfl)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
