-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowBudget

/-! # Aggregate retained-row length in an actual marked term -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S)

private theorem blockWindows_card_sum_le_pattern (t : ℝ) (g : (G t).Config)
    (hg : (G t).Valid g) :
    let K := g.support.preimage Sum.inl Sum.inl_injective.injOn
    ∑ B ∈ K, (auxiliaryLiftFirstExpandedFaces B.val).card ≤ ((G t).pattern g).card := by
  intro K
  let win (B : (G t).Comp) := auxiliaryLiftFirstExpandedFaces B.val
  have hpair : (K : Set (G t).Comp).PairwiseDisjoint win := by
    intro B hB D hD hne
    exact hg.2.1 B D (Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hB))
      (Finsupp.mem_support_iff.mp (Finset.mem_preimage.mp hD)) hne
  let A := K.biUnion win
  let code := auxiliaryOldIncidenceContact U s
  have tag (q : CylOrientedFace (auxiliaryPeriodMap S)) (hq : q ∈ A) : q.2 = true := by
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨D, _, hD⟩ := Finset.mem_biUnion.mp hB
    rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] at hD
    obtain ⟨p, hp, rfl⟩ := hD
    exact (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) p hp.1).1
  have inj : Set.InjOn code (A : Set _) := by
    intro q hq r hr h
    have hb := (auxiliaryBondOrbitEquiv S).injective ((U.auxiliaryPlaquetteEquiv s).symm.injective h)
    exact Prod.ext hb ((tag q hq).trans (tag r hr).symm)
  have hsub : A.image code ⊆ (G t).pattern g := by
    rintro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨.inl B, Finset.mem_preimage.mp hB,
      Finset.mem_image_of_mem code hqB⟩
  change (∑ B ∈ K, (win B).card) ≤ _
  rw [← Finset.card_biUnion hpair]
  exact (Finset.card_image_of_injOn inj).symm.le.trans (Finset.card_le_card hsub)

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Every retained row of a valid actual group is read from a long slot.
-- Its full length is counted once per owner occurrence. The total
-- length is bounded by 75 times the number of faces of the raw group.
theorem auxiliaryLiftFirst_retainedRowLength_le (t : ℝ) (g : (G t).Config)
    (hg : (G t).Valid g) (L : ℕ) (hL : 2 ≤ L)
    [Fintype (AuxiliaryLiftFirstLongSlots U s t g L)]
    (J : AuxiliaryLiftFirstLongSlots U s t g L → StraightRow)
    (f : ∀ i, Fin (J i).length ↪ ↥Ref)
    (hJ : ∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i)) :
    ∑ i, (J i).length ≤ 75 * ((G t).pattern g).card := by
  let K := g.support.preimage Sum.inl Sum.inl_injective.injOn
  let Index (B : ↥K) := Σ d : AuxiliaryLiftFirstRawOwner B.val.val, AuxiliaryOldOwnerSlot B.val.val d
  let length (B : ↥K) (i : Index B) := (auxiliaryLiftFirstRetainedSlot B.val.val i.1 i.2).ncard
  choose A hcount hA htotal using
    (fun B : ↥K => auxiliaryLiftFirst_retainedSlots_budget B.val.val)
  let long (B : ↥K) := (A B).filter fun i => L ≤ length B i
  let E (B : ↥K) :
      (Σ d : AuxiliaryLiftFirstRawOwner B.val.val,
        {j : AuxiliaryOldOwnerSlot B.val.val d // L ≤ (auxiliaryLiftFirstRetainedSlot B.val.val d j).ncard}) ≃
      ↥(long B) :=
    { toFun := fun i => ⟨⟨i.1, i.2.val⟩, Finset.mem_filter.mpr ⟨by
      have hpos : 0 < (auxiliaryLiftFirstRetainedSlot B.val.val i.1 i.2.val).ncard :=
        (by omega : 0 < L).trans_le i.2.property
      have hne := Set.nonempty_of_ncard_ne_zero hpos.ne'
      obtain ⟨q, hq⟩ := hne
      have he : auxiliaryOldOwnerSlot B.val.val i.1 q = i.2.val := hq.2
      rw [← he]
      exact hA B i.1 q hq.1, i.2.property⟩⟩
      invFun := fun i => ⟨i.val.1, ⟨i.val.2, (Finset.mem_filter.mp i.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : AuxiliaryLiftFirstLongSlots U s t g L ≃ Σ B : ↥K, ↥(long B) :=
    Equiv.sigmaCongrRight E
  calc
    (∑ i, (J i).length) =
        ∑ p : Σ B : ↥K, ↥(long B), length p.1 p.2.val :=
      Fintype.sum_equiv e _ _ fun i => (hJ i).1
    _ = ∑ B : ↥K, ∑ i ∈ long B, length B i := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun B _ => Finset.sum_coe_sort (long B) (length B)
    _ ≤ ∑ B : ↥K, 75 * (auxiliaryLiftFirstExpandedFaces B.val.val).card := by
      apply Finset.sum_le_sum
      intro B _
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans (htotal B)
    _ = 75 * ∑ B ∈ K, (auxiliaryLiftFirstExpandedFaces B.val).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_coe_sort K (fun B => 75 * (auxiliaryLiftFirstExpandedFaces B.val).card)
    _ ≤ _ := Nat.mul_le_mul_left _ (blockWindows_card_sum_le_pattern U s t g hg)

/-- The complete retained rows of a valid marked group admit the
multiplicity bound on their total length, with their exact slices intact. -/
theorem auxiliaryLiftFirstGas_retainedRowCover_lengthBound (t : ℝ) (g : (G t).Config)
    (hg : (G t).Valid g) (L : ℕ) (hL : 2 ≤ L) :
    let I := AuxiliaryLiftFirstLongSlots U s t g L
    ∃ (hI : Fintype I) (J : I → StraightRow) (f : ∀ i, Fin (J i).length ↪ ↥Ref),
      (∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i)) ∧
      (∀ i k, (f i k).val ∈ (G t).pattern g) ∧
      @Finset.sum _ _ _ hI.elems (fun i => (J i).length) ≤ 75 * ((G t).pattern g).card := by
  obtain ⟨hI, J, f, hreads, hsub⟩ := auxiliaryLiftFirstGas_retainedRowCover U s t g L hL
  let _ : Fintype (AuxiliaryLiftFirstLongSlots U s t g L) := hI
  exact ⟨hI, J, f, hreads, hsub, auxiliaryLiftFirst_retainedRowLength_le U s t g hg L hL J f hreads⟩

end
end TiltedIsing.Impl.RG
