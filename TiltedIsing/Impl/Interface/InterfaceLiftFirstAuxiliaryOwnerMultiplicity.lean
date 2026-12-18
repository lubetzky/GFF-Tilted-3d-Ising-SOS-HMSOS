-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryMarkEligibility
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerMultiplicity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryThirdCover

/-! # Original owners and multiplicity of revised row pieces

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]. Carried outer faces are counted under
their original owner; inner owners retain exactly their common faces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The carried inner footprint consists of its surviving faces and the
whole outer footprints of defects whose added faces meet the inner footprint.
The contact is tested on the common lift before reading cylinder orbits. -/
theorem auxiliaryLiftFirst_innerAssignedFootprint_eq {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryInnerDefect X.history.lower) :
    let h := X.history.lower
    let Q := cylLiftFirstHistoryInnerFootprint h d
    cylLiftFirstHistoryAssignedFootprint h (Sum.inr d) =
      (Q ∩ orientedReferenceFaces (auxiliaryReference S)) ∪
        ⋃ a : CylHistoryOuterDefect h,
          ⋃ _ : (Q ∩ cylAxisDefectAddedFaces a.val).Nonempty, cylLiftFirstHistoryOuterFootprint h a := by
  intro h Q
  change cylLiftFirstHistoryCarriedFootprint h d = _
  ext r
  constructor
  · intro hr
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
    rcases hrq with ⟨rfl, _, hφ⟩ | ⟨a, hqa, hra⟩
    · exact Or.inl ⟨hq, hφ⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ⟨q, hq, hqa⟩, hra⟩)
  · rintro (⟨hrQ, hrφ⟩ | hr)
    · obtain ⟨a, _, hf⟩ := Set.mem_iUnion₂.mp hrQ
      exact Set.mem_iUnion₂.mpr ⟨r, hrQ, Or.inl ⟨rfl, hf.1, hrφ⟩⟩
    · obtain ⟨a, ⟨q, hq, hqa⟩, hra⟩ := Set.mem_iUnion₂.mp hr
      exact Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨a, hqa, hra⟩⟩

/-- An actual lower component's footprint is covered by its original outer
pieces and its surviving inner pieces. Each outer defect enters the union
through its own index even when several inner defects carry all its pieces
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem auxiliaryLiftFirst_lowerFootprint_eq_originalOwners {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (C : (cylLiftFirstHistoryOverlapGraph X.history.lower).ConnectedComponent) :
    let h := X.history.lower
    cylLiftFirstHistoryFootprint h C =
      (⋃ a : CylHistoryOuterDefect h, ⋃ _ : Sum.inl a ∈ C.supp, cylLiftFirstHistoryOuterFootprint h a) ∪
      (⋃ d : CylHistoryInnerDefect h, ⋃ _ : Sum.inr d ∈ C.supp,
        cylLiftFirstHistoryInnerFootprint h d ∩ orientedReferenceFaces (auxiliaryReference S)) := by
  intro h
  ext q
  constructor
  · intro hq
    obtain ⟨a | d, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ha, hqa⟩)
    · have hr := auxiliaryLiftFirst_innerAssignedFootprint_eq X d
      dsimp only at hr
      rw [hr] at hqa
      rcases hqa with hret | hcarry
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d, ha, hret⟩)
      · obtain ⟨a, hmeet, houter⟩ := Set.mem_iUnion₂.mp hcarry
        have hi : q ∈ cylLiftFirstHistoryAssignedFootprint h (Sum.inr d) :=
          hr.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨a, hmeet, houter⟩)
        have hadj : (cylLiftFirstHistoryOverlapGraph h).Adj (Sum.inl a) (Sum.inr d) :=
          ⟨Sum.inl_ne_inr, q, houter, hi⟩
        have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        have hm : Sum.inl a ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (hc.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha))
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hm, houter⟩)
  · rintro (ho | hi)
    · obtain ⟨a, ha, hq⟩ := Set.mem_iUnion₂.mp ho
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hq⟩
    · obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hi
      have hr := auxiliaryLiftFirst_innerAssignedFootprint_eq X d
      dsimp only at hr
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr d, hd, hr.symm ▸ Or.inl hq⟩

/-- Before expansion, a three-stage base component contains exactly the old
faces from the original lower owners and the third-stage owners in that
component (§3.3.3 [`sec:interface-components`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirst_baseFootprint_eq_originalOwners {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (C : (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent) :
    let h := X.history.lower
    let F := X.history.verticalDefects
    (cylLiftFirstInterfaceBaseFootprintComponents h F C).1 =
      (⋃ a : CylHistoryOuterDefect h, ⋃ _ : cylLiftFirstInterfaceLowerBaseObject h F (Sum.inl a) ∈ C.supp,
        cylLiftFirstHistoryOuterFootprint h a) ∪
      (⋃ d : CylHistoryInnerDefect h, ⋃ _ : cylLiftFirstInterfaceLowerBaseObject h F (Sum.inr d) ∈ C.supp,
        cylLiftFirstHistoryInnerFootprint h d ∩ orientedReferenceFaces (auxiliaryReference S)) ∪
      (⋃ d : ↥F, ⋃ _ : Sum.inr d ∈ C.supp,
        cylLiftFirstInterfaceBaseAssignedFootprint h F (Sum.inr d)) := by
  intro h F
  ext q
  change (q ∈ ⋃ d ∈ C.supp, cylLiftFirstInterfaceBaseAssignedFootprint h F d) ↔ _
  constructor
  · intro hq
    obtain ⟨D | v, hD, hq⟩ := Set.mem_iUnion₂.mp hq
    · change q ∈ cylLiftFirstHistoryFootprint h D at hq
      have hh := auxiliaryLiftFirst_lowerFootprint_eq_originalOwners X D
      dsimp only at hh
      rw [hh] at hq
      rcases hq with ho | hi
      · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp ho
        have he := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
        exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨a, by
          unfold cylLiftFirstInterfaceLowerBaseObject
          rwa [he], hqa⟩))
      · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hi
        have he := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hd
        exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨d, by
          unfold cylLiftFirstInterfaceLowerBaseObject
          rwa [he], hqd⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, hD, hq⟩)
  · rintro ((ho | hi) | hv)
    · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp ho
      exact Set.mem_iUnion₂.mpr ⟨cylLiftFirstInterfaceLowerBaseObject h F (Sum.inl a), ha,
        Set.mem_iUnion₂.mpr ⟨Sum.inl a,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hqa⟩⟩
    · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hi
      have hh := auxiliaryLiftFirst_innerAssignedFootprint_eq X d
      dsimp only at hh
      exact Set.mem_iUnion₂.mpr ⟨cylLiftFirstInterfaceLowerBaseObject h F (Sum.inr d), hd,
        Set.mem_iUnion₂.mpr ⟨Sum.inr d,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hh.symm ▸ Or.inl hqd⟩⟩
    · obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hv
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr d, hd, hqd⟩

private theorem liftFirstFaces_subset_periodicCollar
    {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3) (σ : Cube → Bool)
    (D : Set (CylAxisSquareTorus P i)) :
    cylLiftFirstFaces P i σ D ⊆ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D)) := by
  intro q hq
  obtain ⟨a, _, hf⟩ := Set.mem_iUnion₂.mp hq
  have hs : nbhd2 (cylLiftedSupportComponent P i D a) ⊆ nbhd2 (cylAxisSupportLift P i D) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  exact ⟨hf.1, hs hf.2.1, hs hf.2.2⟩

/-- A reference orbit is charged to at most 25 actual outer owners. -/
theorem auxiliaryLiftFirst_outerFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    (X.history.lower.outerDefects.filter fun d =>
      q ∈ cylOrientedFace P '' cylLiftFirstFaces P 0 (auxiliaryReference S) d.support).card ≤ 25 := by
  intro P
  refine (Finset.card_le_card ?_).trans (auxiliaryHistory_outerFootprint_multiplicity_le X q)
  intro d hd
  obtain ⟨hd, hq⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd, Set.image_mono (liftFirstFaces_subset_periodicCollar P 0 _ _) hq⟩

/-- A common reference orbit is charged to at most 25 actual inner owners. -/
theorem auxiliaryLiftFirst_innerRetainedFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    (X.history.lower.innerDefects.attach.filter fun d => q ∈ cylOrientedFace P ''
      (cylLiftFirstHistoryInnerFootprint X.history.lower d ∩
        orientedReferenceFaces (auxiliaryReference S))).card ≤ 25 := by
  intro P
  refine (Finset.card_le_card ?_).trans (auxiliaryHistory_innerRetainedFootprint_multiplicity_le X q)
  intro d hd
  obtain ⟨_, hq⟩ := Finset.mem_filter.mp hd
  obtain ⟨r, hr, rfl⟩ := hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨r, ⟨liftFirstFaces_subset_periodicCollar P 1 _ _ hr.1,
    hr.2⟩, rfl⟩⟩

/-- A reference orbit is charged to at most 25 actual third-stage owners. -/
theorem auxiliaryLiftFirst_verticalFootprint_multiplicity_le {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (q : CylOrientedFace (auxiliaryPeriodMap S)) :
    let P := auxiliaryPeriodMap S
    (X.history.verticalDefects.attach.filter fun d => q ∈ cylOrientedFace P ''
      cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects
        (Sum.inr d)).card ≤ 25 := by
  intro P
  refine (Finset.card_le_card ?_).trans (auxiliaryHistory_verticalFootprint_multiplicity_le X q)
  intro d hd
  obtain ⟨hd, hq⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd, Set.image_mono (liftFirstFaces_subset_periodicCollar P 2 _ _) hq⟩

end
end TiltedIsing.Impl.Interface
