-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedCutoffSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FullOrderBranchSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAllocationCount

/-! # Full-order allocations in the actual inherited branch series -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The portion of the numerical series in which the marked child
receives every source occurrence. -/
@[expose] noncomputable def inheritedFullOrderSeries {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    ENNReal :=
  inheritedBranchSeries word hw lam tag (fun r owner k t i =>
    if (item5AllocationSlots owner k).length = m + 1 then B r owner k t i else 0)

private theorem inheritedAllocationFactor_sum_full_le {m r : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (k : Fin (r + 2)) :
    (∑ owner : Fin (m + 1) → Fin (r + 2),
      if (item5AllocationSlots owner k).length = m + 1 then
        ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) else 0) ≤ 1 := by
  let E := Equiv.arrowCongr (finCongr hw.symm) (Equiv.refl (Fin (r + 2)))
  let f (owner : Fin word.length → Fin (r + 2)) : ℝ :=
    if (subword word owner k).length = word.length then
      (word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)
    else 0
  have hl (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :
      (subword word (E owner) i).length = (item5AllocationSlots owner i).length := by
    rw [item5_subword_eq_allocationSlots, List.length_map]
    let G : {l : Fin word.length // (E owner) l = i} ≃ {l : Fin (m + 1) // owner l = i} :=
      (finCongr hw).subtypeEquivOfSubtype (p := fun t => owner t = i)
    have hc := Fintype.card_congr
      (((item5AllocationSlotsEquiv (E owner) i).trans G).trans (item5AllocationSlotsEquiv owner i).symm)
    exact (Fintype.card_fin _).symm.trans (hc.trans (Fintype.card_fin _))
  let a := ((2 : ℝ) ^ word.length)⁻¹
  have hn (o) : 0 ≤ f o := by unfold f; split <;> positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : (∑ o, ENNReal.ofReal (f (E o))) = 1 := by
    rw [Fintype.sum_equiv E _ (fun o => ENNReal.ofReal (f o)) (fun _ => rfl),
      ← ENNReal.ofReal_sum_of_nonneg (fun o _ => hn o)]
    simpa only [ENNReal.ofReal_one] using
      congrArg ENNReal.ofReal (item5_sourceAllocationWeight_fullOrder_sum word k)
  calc
    _ = ENNReal.ofReal a * ∑ o, ENNReal.ofReal (f (E o)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      have ht : (subword word (E o) k).length = word.length ↔
          (item5AllocationSlots o k).length = m + 1 := by rw [hl, hw]
      by_cases h : (item5AllocationSlots o k).length = m + 1
      · have hf : f (E o) =
            (word.length.factorial : ℝ)⁻¹ * ∏ i, ((item5AllocationSlots o i).length.factorial : ℝ) := by
          unfold f
          rw [ite_eq_left (ht.mpr h)]
          simp_rw [hl]
        rw [ite_eq_left h, hf, ← ENNReal.ofReal_mul ha]
        have hlen (i : Fin (r + 2)) :
            (item5AllocationSlots (o ∘ Fin.cast hw) i).length =
              (item5AllocationSlots o i).length := by
          have hlen' := hl o i
          change (subword word (o ∘ Fin.cast hw) i).length = _ at hlen'
          simpa only [item5_subword_eq_allocationSlots, List.length_map] using hlen'
        simp only [item5InheritedAllocationFactor, a, hlen]
      · have hf : f (E o) = 0 := ite_eq_right (fun hh => h (ht.mp hh))
        simp only [h, ite_false, hf, ENNReal.ofReal_zero, mul_zero]
    _ ≤ 1 := by
      rw [hs, mul_one]
      exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))

/-- In the full-order part an inherited marked child pays its own
activity and at least one ordinary sibling. If the tag is on a
distinct sibling, that sibling supplies the tagged activity. -/
theorem inheritedFullOrderSeries_le_of_childActivities {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam δ E ET : ℝ) (q d : ENNReal)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hET : 0 ≤ ET) (hsmall : lam * δ ≤ 1)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal)
    (hB : ∀ r owner k i, (item5AllocationSlots owner k).length = m + 1 →
      B r owner k false i ≤ (if i = k then d * ENNReal.ofReal E else ENNReal.ofReal δ) ∧
      B r owner k true i ≤ q * (if i = k then d * ENNReal.ofReal ET else 1)) :
    inheritedFullOrderSeries word hw lam false B ≤ d * ENNReal.ofReal (2 * lam * δ * E) ∧
    inheritedFullOrderSeries word hw lam true B ≤
      q * d * ENNReal.ofReal (2 * lam * (δ * ET + E)) := by
  let W (r : ℕ) := ENNReal.ofReal
    (4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  let U₀ (r : ℕ) := d * (ENNReal.ofReal E * ENNReal.ofReal δ ^ (r + 1))
  let U₁ (r : ℕ) :=
    q * d * (ENNReal.ofReal ET * ENNReal.ofReal δ ^ (r + 1) +
      ((r + 1 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal δ ^ r))
  let allocation r (o : Fin (m + 1) → Fin (r + 2)) :=
    ENNReal.ofReal (item5InheritedAllocationFactor word (o ∘ Fin.cast hw))
  have hbound (tag : Bool) :
      inheritedFullOrderSeries word hw lam tag B ≤
        ∑' r, W r * (((r + 2 : ℕ) : ENNReal) * if tag then U₁ r else U₀ r) := by
    unfold inheritedFullOrderSeries inheritedBranchSeries
    apply ENNReal.tsum_le_tsum
    intro r
    let U := if tag then U₁ r else U₀ r
    have hw' : ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1)) = W r := by
      unfold W
      rw [show (r + 1 + 1 : ℕ) = r + 2 from rfl, one_div, inv_pow]
    rw [hw', ENNReal.tsum_comm]
    have hrow (o : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
        (h : (item5AllocationSlots o k).length = m + 1) :
        (if tag then ∑ p, ∏ i, B r o k (i == p) i else ∏ i, B r o k false i) ≤ U := by
      cases tag
      · change (∏ i, B r o k false i) ≤ U₀ r
        refine (Finset.prod_le_prod (fun i _ => (hB r o k i h).1)).trans_eq ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ite_eq_left rfl]
        have he : (∏ i ∈ Finset.univ.erase k,
            if i = k then d * ENNReal.ofReal E else ENNReal.ofReal δ) =
            ENNReal.ofReal δ ^ (r + 1) := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)]
          simp
        rw [he]
        unfold U₀
        ac_rfl
      · change (∑ p, ∏ i, B r o k (i == p) i) ≤ U₁ r
        let a i := if i = k then d * ENNReal.ofReal E else ENNReal.ofReal δ
        let t i := q * if i = k then d * ENNReal.ofReal ET else 1
        have hp (p : Fin (r + 2)) :
            (∏ i, B r o k (i == p) i) ≤ t p * ∏ i ∈ Finset.univ.erase p, a i := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), beq_self_eq_true, mul_comm]
          refine mul_le_mul' (hB r o k p h).2 (Finset.prod_le_prod fun i hi => ?_)
          have hi' := (Finset.mem_erase.mp hi).1
          rw [beq_eq_false_iff_ne.mpr hi']
          exact (hB r o k i h).1
        refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
        simp only [t, mul_assoc, ← Finset.mul_sum]
        rw [Env.fullOrderTagCap]
        unfold U₁
        rw [mul_add, mul_add]
        congr 1 <;> ac_rfl
    have hsum (k : Fin (r + 2)) :
        (∑' o : Fin (m + 1) → Fin (r + 2),
          (if (item5AllocationSlots o k).length = m + 1 then allocation r o else 0) * (W r * U))
          ≤ W r * U := by
      rw [ENNReal.tsum_mul_right, tsum_fintype]
      exact (mul_le_mul_left (inheritedAllocationFactor_sum_full_le word hw k) _).trans_eq (one_mul _)
    have hrowSum (k : Fin (r + 2)) :
        (∑' o : Fin (m + 1) → Fin (r + 2), (allocation r o * W r) *
          (if tag then ∑ p, ∏ i, if (item5AllocationSlots o k).length = m + 1 then
            B r o k (i == p) i else 0
          else ∏ i, if (item5AllocationSlots o k).length = m + 1 then B r o k false i else 0))
          ≤ W r * U := by
      refine (ENNReal.tsum_le_tsum fun o => ?_).trans (hsum k)
      by_cases h : (item5AllocationSlots o k).length = m + 1
      · simp only [h, ite_true]
        exact (mul_le_mul_right (hrow o k h) _).trans_eq (by ac_rfl)
      · cases tag <;> simp [h, Finset.prod_const, Fintype.card_fin]
    refine (ENNReal.tsum_le_tsum hrowSum).trans_eq ?_
    rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, U]
    ac_rfl
  constructor
  · refine (hbound false).trans ?_
    have he (r : ℕ) : W r * (((r + 2 : ℕ) : ENNReal) * U₀ r) =
        d * (W r * (((r + 2 : ℕ) : ENNReal) *
          (ENNReal.ofReal E * ENNReal.ofReal δ ^ (r + 1)))) := by unfold U₀; ac_rfl
    simp only [Bool.false_eq_true, ite_false, he, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (sineBranch_taggedSeries_le lam δ E hlam hδ hE hsmall) d
  · refine (hbound true).trans ?_
    let k (r : ℕ) : Fin (r + 2) := 0
    have he (r : ℕ) : W r * (((r + 2 : ℕ) : ENNReal) * U₁ r) =
        q * (W r * (((r + 2 : ℕ) : ENNReal) * (1 * d) *
          ∑ i, (if i = k r then ENNReal.ofReal ET else 1) *
            ∏ j ∈ Finset.univ.erase i, if j = k r then ENNReal.ofReal E else ENNReal.ofReal δ)) := by
      rw [Env.fullOrderTagCap]
      unfold U₁
      simp only [one_mul]
      ac_rfl
    simp only [ite_true, he, ENNReal.tsum_mul_left]
    exact (mul_le_mul_right (item5_fullOrderBranch_taggedSeries_le k lam δ E ET 1 d hlam hδ hE hET hsmall) q)
      |>.trans_eq (by simp [mul_assoc])

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
