-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerRows
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive

/-! # Bounded incidence multiplicity in the lower auxiliary sorting frames -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem cylAxisFootprint_multiplicity_le_of_finiteIndex
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {σ : Cube → Bool}
    (F : Finset (CylAxisDefect P i σ)) (hsep : CylAxisDefectFamilySeparated F)
    (hne : ∀ d ∈ F, d.support.Nonempty)
    (hfin : F.Nonempty → CylFiniteIndex (cylRot i P)) (q : CylOrientedFace P) :
    (F.filter fun d => q ∈ cylOrientedFace P '' axisReferenceFootprint i σ
        (nbhd2 (cylAxisSupportLift P i d.support))).card ≤ 25 := by
  by_cases hF : F.Nonempty
  · let P' := cylRot i P
    have : (CylAxisPeriods P' 2).FiniteIndex := hfin hF
    let f := cylRotOrbitEquiv P i q
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (cylVerticalFaceIndex f).1
    refine (Finset.card_le_card ?_).trans
      (cylAxisDefect_nbhd2_blockCount F hsep hne v)
    intro d hd
    obtain ⟨hdF, hdq⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hdF, ?_⟩
    let D := (Set.toFinite (show Set (CylAxisSquareTorus P' 2) from d.support)).toFinset
    have hD : (D : Set (CylAxisSquareTorus P' 2)) = d.support := (Set.toFinite _).coe_toFinset
    have hm : f ∈ cylOrientedFace P' '' axisReferenceFootprint 2 (axisRotatedConfig i σ)
        (nbhd2 (cylAxisSupportLift P' 2 (D : Set _))) := by
      rw [← cylAxisFootprint_rotated_orbits, hD]
      exact Set.mem_image_of_mem _ hdq
    rw [cylVerticalFootprint_eq_indices] at hm
    have hslot : (cylVerticalFaceIndex f).1 ∈ cylCoverSlots P' 2 D := by
      have hi := hm.2
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
    rw [← hv] at hslot
    have hn := (mk_mem_cylCoverSlots_iff P' 2 D v).mp hslot
    rw [hD] at hn
    exact hn
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

/-- An actual reference orbit is incident to at most 25 outer defect collars,
counted by the original outer owners (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_outerFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    (X.history.lower.outerDefects.filter fun d => q ∈ cylOrientedFace P ''
      axisReferenceFootprint 0 (auxiliaryReference S) (nbhd2 (cylAxisSupportLift P 0 d.support))).card
        ≤ 25 := by
  intro P
  apply cylAxisFootprint_multiplicity_le_of_finiteIndex _
    X.history.lower.outerSeparated X.history.lower.outerSupportsNonempty _ q
  intro hne
  apply cylRotFiniteIndex_auxiliary S 0
  apply Nat.pos_of_ne_zero
  intro hz
  rw [(auxiliaryHistory_inactiveDefects X).1 hz] at hne
  exact Finset.not_nonempty_empty hne

/-- A retained reference orbit is incident to at most 25 original inner
collars. This bound counts the surviving pieces before carrying any outer
pieces into the inner footprints (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_innerRetainedFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    let F := X.history.lower.innerDefects
    (F.attach.filter fun d => q ∈ cylOrientedFace P ''
      (cylHistoryInnerFootprint X.history.lower d ∩ orientedReferenceFaces (auxiliaryReference S))).card
        ≤ 25 := by
  intro P F
  let A := F.attach.filter fun d => q ∈ cylOrientedFace P ''
    (cylHistoryInnerFootprint X.history.lower d ∩ orientedReferenceFaces (auxiliaryReference S))
  let B := F.filter fun d => q ∈ cylOrientedFace P ''
    axisReferenceFootprint 1 X.history.lower.intermediate (nbhd2 (cylAxisSupportLift P 1 d.support))
  have hAB : A.map (Function.Embedding.subtype (· ∈ F)) ⊆ B := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨a.property, ⟨r, hr.1, rfl⟩⟩
  have hB : B.card ≤ 25 := by
    apply cylAxisFootprint_multiplicity_le_of_finiteIndex _
      X.history.lower.innerSeparated X.history.lower.innerSupportsNonempty _ q
    intro hne
    apply cylRotFiniteIndex_auxiliary S 1
    apply Nat.pos_of_ne_zero
    intro hz
    rw [(auxiliaryHistory_inactiveDefects X).2 hz] at hne
    exact Finset.not_nonempty_empty hne
  exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hAB).trans hB)

/-- An actual lower component's footprint is covered by its original outer
pieces and its surviving inner pieces. Each outer defect enters the union
through its own index even when several inner defects carry all its pieces
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem auxiliaryHistory_lowerFootprint_eq_originalOwners {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (C : (cylHistoryOverlapGraph X.history.lower).ConnectedComponent) :
    let h := X.history.lower
    cylHistoryFootprint h C =
      (⋃ a : CylHistoryOuterDefect h, ⋃ _ : Sum.inl a ∈ C.supp, cylHistoryOuterFootprint h a) ∪
      (⋃ d : CylHistoryInnerDefect h, ⋃ _ : Sum.inr d ∈ C.supp,
        cylHistoryInnerFootprint h d ∩ orientedReferenceFaces (auxiliaryReference S)) := by
  intro h
  ext q
  constructor
  · intro hq
    obtain ⟨a | d, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ha, hqa⟩)
    · have hr := auxiliaryHistory_innerAssignedFootprint_eq X d
      dsimp only at hr
      rw [hr] at hqa
      rcases hqa with hret | hcarry
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d, ha, hret⟩)
      · obtain ⟨a, hmeet, houter⟩ := Set.mem_iUnion₂.mp hcarry
        have hi : q ∈ cylHistoryAssignedFootprint h (Sum.inr d) :=
          hr.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨a, hmeet, houter⟩)
        have hadj : (cylHistoryOverlapGraph h).Adj (Sum.inl a) (Sum.inr d) :=
          ⟨Sum.inl_ne_inr, q, houter, hi⟩
        have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        have hm : Sum.inl a ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (hc.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha))
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hm, houter⟩)
  · rintro (ho | hi)
    · obtain ⟨a, ha, hq⟩ := Set.mem_iUnion₂.mp ho
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hq⟩
    · obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hi
      have hr := auxiliaryHistory_innerAssignedFootprint_eq X d
      dsimp only at hr
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr d, hd, hr.symm ▸ Or.inl hq⟩

/-- Before expansion, a three-stage base component contains exactly the old
faces from the original lower owners and the third-stage owners in that
component (§3.3.3 [`sec:interface-components`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_baseFootprint_eq_originalOwners {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (C : (cylInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent) :
    let h := X.history.lower
    let F := X.history.verticalDefects
    (cylInterfaceBaseFootprintComponents h F C).1 =
      (⋃ a : CylHistoryOuterDefect h, ⋃ _ : cylInterfaceLowerBaseObject h F (Sum.inl a) ∈ C.supp,
        cylHistoryOuterFootprint h a) ∪
      (⋃ d : CylHistoryInnerDefect h, ⋃ _ : cylInterfaceLowerBaseObject h F (Sum.inr d) ∈ C.supp,
        cylHistoryInnerFootprint h d ∩ orientedReferenceFaces (auxiliaryReference S)) ∪
      (⋃ d : ↥F, ⋃ _ : Sum.inr d ∈ C.supp,
        cylInterfaceBaseAssignedFootprint h F (Sum.inr d)) := by
  intro h F
  ext q
  change (q ∈ ⋃ d ∈ C.supp, cylInterfaceBaseAssignedFootprint h F d) ↔ _
  constructor
  · intro hq
    obtain ⟨D | v, hD, hq⟩ := Set.mem_iUnion₂.mp hq
    · change q ∈ cylHistoryFootprint h D at hq
      have hh := auxiliaryHistory_lowerFootprint_eq_originalOwners X D
      dsimp only at hh
      rw [hh] at hq
      rcases hq with ho | hi
      · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp ho
        have he := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
        exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨a, by
          unfold cylInterfaceLowerBaseObject
          rwa [he], hqa⟩))
      · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hi
        have he := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hd
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨d, by
          unfold cylInterfaceLowerBaseObject
          rwa [he], hqd⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, hD, hq⟩)
  · rintro ((ho | hi) | hv)
    · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp ho
      exact Set.mem_iUnion₂.mpr ⟨cylInterfaceLowerBaseObject h F (Sum.inl a), ha,
        Set.mem_iUnion₂.mpr ⟨Sum.inl a,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hqa⟩⟩
    · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hi
      have hh := auxiliaryHistory_innerAssignedFootprint_eq X d
      dsimp only at hh
      exact Set.mem_iUnion₂.mpr ⟨cylInterfaceLowerBaseObject h F (Sum.inr d), hd,
        Set.mem_iUnion₂.mpr ⟨Sum.inr d,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hh.symm ▸ Or.inl hqd⟩⟩
    · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hv
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr d, hd, hqd⟩

end
end TiltedIsing.Impl.Interface
