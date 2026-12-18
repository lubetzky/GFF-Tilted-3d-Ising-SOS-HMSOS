-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Interface.InterfaceComponentsSOSBridge
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeGraph

/-! # Graph data retained by interface-component deletion

The lower defect graph after deletion is the induced graph on retained lower labels, by
`sosCarriedComponents`. The third-stage reference footprint is preserved because the canonical
rebase keeps its quotient support. These are the two graph inputs in the deletion argument of
the proof of Lemma 3.24 [`lem:interface-components`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Lower-stage deletion leaves exactly the induced overlap graph on the retained defects
(the proof of Lemma 3.24 [`lem:interface-components`]). The selected lower labels are those whose base
interface component is retained.
-/
noncomputable def interfaceComponents_lowerDeletion_overlapGraphIso
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ((historyOverlapGraph X.lower).induce
      {d | interfaceComponents_keepLower X keep
        ((historyOverlapGraph X.lower).connectedComponentMk d)}) ≃g
      historyOverlapGraph
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)) :=
  sosGrouping_selectedGraphIso X.lower (interfaceComponents_keepLower X keep)

/-- Every retained lower defect keeps its full assigned common-lift footprint after lower-stage
deletion (the proof of Lemma 3.24 [`lem:interface-components`]).
-/
theorem interfaceComponents_lowerDeletion_assignedFootprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : SosGroupingSelectedIndex X.lower (interfaceComponents_keepLower X keep)) :
    historyAssignedFootprint
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
        (sosGrouping_selectedDefectEquiv X.lower (interfaceComponents_keepLower X keep) d) =
      historyAssignedFootprint X.lower d.1 :=
  sosGrouping_selectedDefectEquiv_footprint X.lower
    (interfaceComponents_keepLower X keep) d

/-- The inclusion from retained lower labels into the old defect graph. -/
def interfaceSelectedLowerGraphInclusion
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    (historyOverlapGraph h).induce
        {d | keep ((historyOverlapGraph h).connectedComponentMk d)} →g
      historyOverlapGraph h where
  toFun d := d.1
  map_rel' := by
    intro a b hadj
    exact hadj

/-- The inclusion-induced component map records which old connected component contains each
component of the retained induced graph. -/
noncomputable def interfaceSelectedInducedComponentToOld
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    ((historyOverlapGraph h).induce
        {d | keep ((historyOverlapGraph h).connectedComponentMk d)}).ConnectedComponent →
      {C : (historyOverlapGraph h).ConnectedComponent // keep C} := by
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := interfaceSelectedLowerGraphInclusion h keep
  intro C
  let a := Classical.choose C.exists_rep
  have ha : a ∈ C.supp := Classical.choose_spec C.exists_rep
  have hrep : GI.connectedComponentMk a = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha
  have haS := a.property
  change keep (G.connectedComponentMk a.1) at haS
  have hkeep : keep (G.connectedComponentMk a.1) := haS
  refine ⟨C.map inc, ?_⟩
  have hm : C.map inc = G.connectedComponentMk a.1 := by
    calc
      C.map inc = (GI.connectedComponentMk a).map inc := congrArg (fun D => D.map inc) hrep.symm
      _ = G.connectedComponentMk (inc a) := SimpleGraph.ConnectedComponent.map_mk inc a
      _ = G.connectedComponentMk a.1 := rfl
  rw [hm]
  exact hkeep

/-- The old-component map is injective. If two retained induced components belong to the same
old component, connectedness of that old component lifts their path to the induced retained
graph, since selection is constant on each old connected component. -/
theorem interfaceSelectedInducedComponentToOld_injective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    Function.Injective (interfaceSelectedInducedComponentToOld h keep) := by
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := interfaceSelectedLowerGraphInclusion h keep
  intro A B hab
  obtain ⟨a, ha⟩ := A.exists_rep
  obtain ⟨b, hb⟩ := B.exists_rep
  have hA : GI.connectedComponentMk a = A :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff A a).mp ha
  have hB : GI.connectedComponentMk b = B :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff B b).mp hb
  have hmA : A.map inc = G.connectedComponentMk a.1 := by
    calc
      A.map inc = (GI.connectedComponentMk a).map inc := congrArg (fun D => D.map inc) hA.symm
      _ = G.connectedComponentMk (inc a) := SimpleGraph.ConnectedComponent.map_mk inc a
      _ = G.connectedComponentMk a.1 := rfl
  have hmB : B.map inc = G.connectedComponentMk b.1 := by
    calc
      B.map inc = (GI.connectedComponentMk b).map inc := congrArg (fun D => D.map inc) hB.symm
      _ = G.connectedComponentMk (inc b) := SimpleGraph.ConnectedComponent.map_mk inc b
      _ = G.connectedComponentMk b.1 := rfl
  have hsame : G.connectedComponentMk a.1 = G.connectedComponentMk b.1 := by
    exact hmA.symm.trans ((congrArg Subtype.val hab).trans hmB)
  let C := G.connectedComponentMk a.1
  have hkeepC : keep C := by
    change keep (G.connectedComponentMk a.1)
    rw [← hmA]
    exact (interfaceSelectedInducedComponentToOld h keep A).property
  have haC : a.1 ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr rfl
  have hbC : b.1 ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mpr hsame.symm
  let lift : C.toSimpleGraph →g GI := {
    toFun := fun x => ⟨x.1, by
      have hx : G.connectedComponentMk x.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2
      change keep (G.connectedComponentMk x.1)
      rw [hx]
      exact hkeepC⟩
    map_rel' := by
      intro x y hxy
      exact hxy
  }
  have hpath := C.connected_toSimpleGraph.preconnected
    ⟨a.1, haC⟩ ⟨b.1, hbC⟩
  obtain ⟨p⟩ := hpath
  have hreach0 : GI.Reachable (lift ⟨a.1, haC⟩) (lift ⟨b.1, hbC⟩) :=
    (p.map lift).reachable
  have heqa : lift ⟨a.1, haC⟩ = a := by
    apply Subtype.ext
    rfl
  have heqb : lift ⟨b.1, hbC⟩ = b := by
    apply Subtype.ext
    rfl
  have hreach : GI.Reachable a b := by
    rw [← heqa, ← heqb]
    exact hreach0
  have hcc := SimpleGraph.ConnectedComponent.sound hreach
  calc
    A = GI.connectedComponentMk a := hA.symm
    _ = GI.connectedComponentMk b := hcc
    _ = B := hB

/-- Every retained old component contains the image of a component of the induced graph. -/
theorem interfaceSelectedInducedComponentToOld_surjective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    Function.Surjective (interfaceSelectedInducedComponentToOld h keep) := by
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := interfaceSelectedLowerGraphInclusion h keep
  intro C
  obtain ⟨d, hd⟩ := C.1.exists_rep
  have hdc : G.connectedComponentMk d = C.1 :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd
  have hds : d ∈ S := by simpa [S, hdc] using C.2
  let a : {d : HistoryDefect h // d ∈ S} := ⟨d, hds⟩
  refine ⟨GI.connectedComponentMk a, ?_⟩
  apply Subtype.ext
  change (GI.connectedComponentMk a).map inc = C.1
  rw [SimpleGraph.ConnectedComponent.map_mk]
  exact hdc

/-- Connected components of the lower history that survive deletion correspond bijectively to
the components of the deleted lower history. -/
noncomputable def interfaceComponents_lowerDeletion_inducedComponentEquiv
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ((historyOverlapGraph X.lower).induce
      {d | interfaceComponents_keepLower X keep
        ((historyOverlapGraph X.lower).connectedComponentMk d)}).ConnectedComponent ≃
      {C : (historyOverlapGraph X.lower).ConnectedComponent //
        interfaceComponents_keepLower X keep C} := by
  exact Equiv.ofBijective (interfaceSelectedInducedComponentToOld X.lower
      (interfaceComponents_keepLower X keep))
    ⟨interfaceSelectedInducedComponentToOld_injective X.lower _,
      interfaceSelectedInducedComponentToOld_surjective X.lower _⟩

noncomputable def interfaceComponents_lowerDeletion_componentEquiv
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {C : (historyOverlapGraph X.lower).ConnectedComponent //
      interfaceComponents_keepLower X keep C} ≃
      (historyOverlapGraph
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))).ConnectedComponent := by
  exact (interfaceComponents_lowerDeletion_inducedComponentEquiv X keep).symm.trans
    (interfaceComponents_lowerDeletion_overlapGraphIso X keep).connectedComponentEquiv

/-- The lower component correspondence preserves the union of assigned footprints.
`sosCarriedComponents` preserves each retained defect footprint, so the induced component
correspondence preserves their unions (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_lowerDeletion_componentEquiv_footprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph X.lower).ConnectedComponent //
      interfaceComponents_keepLower X keep C}) :
    historyFootprint
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
        (interfaceComponents_lowerDeletion_componentEquiv X keep C) =
      historyFootprint X.lower C.1 := by
  classical
  let G := historyOverlapGraph X.lower
  let keepLower := interfaceComponents_keepLower X keep
  let S : Set (HistoryDefect X.lower) := {d | keepLower (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := interfaceSelectedLowerGraphInclusion X.lower keepLower
  let eOld := interfaceComponents_lowerDeletion_inducedComponentEquiv X keep
  let iso := interfaceComponents_lowerDeletion_overlapGraphIso X keep
  let cI := eOld.symm C
  have hcI : eOld cI = C := eOld.apply_symm_apply C
  let e := iso.toEquiv
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    have htargetCC :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff (iso.connectedComponentEquiv cI) d).mp hd
    let a := e.symm d
    have haComp : GI.connectedComponentMk a = cI := by
      change GI.connectedComponentMk (iso.symm d) = cI
      apply (SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map
        (φ := iso) (C := cI)).mpr
      change (historyOverlapGraph
        (sosSelectedTwoStepHistory X.lower keepLower)).connectedComponentMk d =
          cI.map iso
      exact htargetCC
    have hmap : eOld (GI.connectedComponentMk a) = C :=
      (congrArg eOld haComp).trans hcI
    have hdc : G.connectedComponentMk a.1 = C.1 := by
      apply congrArg Subtype.val at hmap
      change (GI.connectedComponentMk a).map inc = C.1 at hmap
      rw [SimpleGraph.ConnectedComponent.map_mk] at hmap
      exact hmap
    have hsource := (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 a.1).mpr hdc
    have hfp := sosGrouping_selectedDefectEquiv_footprint X.lower keepLower a
    have hda : e a = d := e.apply_symm_apply d
    have hqd' : q ∈ historyAssignedFootprint
        (sosSelectedTwoStepHistory X.lower keepLower) (e a) := by
      rw [hda]
      exact hqd
    exact Set.mem_iUnion₂.mpr ⟨a.1, hsource,
      (congrArg (fun A => q ∈ A) hfp).mp hqd'⟩
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    have hdc : G.connectedComponentMk d = C.1 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd
    have hdS : d ∈ S := by
      change keepLower (G.connectedComponentMk d)
      rw [hdc]
      exact C.2
    let a : {d : HistoryDefect X.lower // d ∈ S} := ⟨d, hdS⟩
    have hmap : eOld (GI.connectedComponentMk a) = C := by
      apply Subtype.ext
      change (GI.connectedComponentMk a).map inc = C.1
      rw [SimpleGraph.ConnectedComponent.map_mk]
      exact hdc
    have haComp : GI.connectedComponentMk a = cI :=
      eOld.injective (hmap.trans hcI.symm)
    have htargetCC :
        (historyOverlapGraph
          (sosSelectedTwoStepHistory X.lower keepLower)).connectedComponentMk (e a) =
            iso.connectedComponentEquiv cI := by
      change (historyOverlapGraph
        (sosSelectedTwoStepHistory X.lower keepLower)).connectedComponentMk (e a) =
          cI.map iso
      exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
        (φ := iso) (C := cI)).mpr
          ((SimpleGraph.ConnectedComponent.mem_supp_iff cI a).mpr haComp)
    have htarget :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff (iso.connectedComponentEquiv cI) (e a)).mpr
        htargetCC
    have hfp := sosGrouping_selectedDefectEquiv_footprint X.lower keepLower a
    exact Set.mem_iUnion₂.mpr ⟨e a, htarget,
      (congrArg (fun A => q ∈ A) hfp).mpr hqd⟩

/-- Recomputing the third-stage defect over the retained lower history leaves its transverse
support unchanged (the proof of Lemma 3.24 [`lem:interface-components`]).
-/
theorem interfaceComponents_rebasedRetainedVerticalFootprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥(interfaceRetainedVerticalDefects X keep)) :
    axisReferenceFootprint 2 φ.1
        (nbhd2 (axisSupportLift 2
          (interfaceComponents_rebasedRetainedVerticalDefect X keep d).support)) =
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.support)) := by
  rw [interfaceComponents_rebasedRetainedVerticalDefect_support]

/-- Consequently the overlap predicate between any two retained third-stage states is
unchanged by deletion. This is the vertical–vertical part of the interface graph restriction.
-/
theorem interfaceComponents_rebasedRetainedVerticalOverlap
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d e : ↥(interfaceRetainedVerticalDefects X keep)) :
    ((axisReferenceFootprint 2 φ.1
        (nbhd2 (axisSupportLift 2
          (interfaceComponents_rebasedRetainedVerticalDefect X keep d).support)) ∩
      axisReferenceFootprint 2 φ.1
        (nbhd2 (axisSupportLift 2
          (interfaceComponents_rebasedRetainedVerticalDefect X keep e).support))).Nonempty ↔
      (axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.support)) ∩
        axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 e.1.support))).Nonempty) := by
  rw [interfaceComponents_rebasedRetainedVerticalFootprint,
    interfaceComponents_rebasedRetainedVerticalFootprint]

/-- The interface restriction equals the final surface of the canonical SOS-deleted lower
history (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceComponents_restrictedOutput_eq_selectedHistoryFinal
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    interfaceRestrictedOutput X.lower X.verticalDefects keep =
      (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)).finalSurface := by
  have hfinal :
      (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)).finalSurface =
        sosSelectedFinal X.lower (interfaceComponents_keepLower X keep) := by
    change combineAxisDefectFamily n Θ₁ Θ₂ 1
      (sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep))
      (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep))
      (sosSelectedRebasedInnerFamily_separated X.lower
        (interfaceComponents_keepLower X keep)) = _
    exact sosSelectedRebasedInnerFamily_patch_eq X.lower (interfaceComponents_keepLower X keep)
  exact (interfaceComponents_restrictedOutput_eq_sosSelected X keep).trans hfinal.symm

/-- The deleted lower history with its final surface written as the retained reference output.
Its outer and inner defect families are exactly those of the canonical SOS deletion. -/
noncomputable def interfaceComponents_deletedLowerHistory
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    twoStepHistory n Θ₁ Θ₂ φ hφ := by
  let H := sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)
  let hEq := interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep
  exact { H with
    finalSurface := interfaceRestrictedOutput X.lower X.verticalDefects keep
    finalPeriodic := by rw [hEq]; exact H.finalPeriodic
    finalSos := by rw [hEq]; exact H.finalSos
    finalIsPatch := hEq.trans H.finalIsPatch
    innerTetris := by rw [hEq]; exact H.innerTetris }

/-- The rebased retained family expressed over the exact final-surface type of the selected
lower history. -/
noncomputable def interfaceComponents_rebasedRetainedVerticalFamilySelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2
      (interfaceComponents_deletedLowerHistory X keep).finalSurface) := by
  change Finset (AxisTorusDefect n Θ₁ Θ₂ 2
    (interfaceRestrictedOutput X.lower X.verticalDefects keep))
  exact interfaceComponents_rebasedRetainedVerticalFamily X keep

/-- Rebasing retained vertical defects is injective: equality of rebased states gives equality of
supports, and the old separated family has nonempty supports. -/
theorem interfaceComponents_rebasedRetainedVerticalDefect_injective
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    Function.Injective (interfaceComponents_rebasedRetainedVerticalDefect X keep) := by
  intro d e hde
  apply Subtype.ext
  have hs : d.1.support = e.1.support := by
    have hs' := congrArg AxisTorusDefect.support hde
    rw [interfaceComponents_rebasedRetainedVerticalDefect_support,
      interfaceComponents_rebasedRetainedVerticalDefect_support] at hs'
    exact hs'
  have hdmem : d.1 ∈ X.verticalDefects := (Finset.mem_filter.mp d.2).1
  have hemem : e.1 ∈ X.verticalDefects := (Finset.mem_filter.mp e.2).1
  by_contra hne
  obtain ⟨q, hq⟩ := X.verticalNonempty d.1 hdmem
  have hqe : q ∈ e.1.support := by rw [← hs]; exact hq
  exact X.verticalSeparated d.1 hdmem e.1 hemem hne q hq q hqe (Or.inl rfl)

/-- The retained source-label subtype is equivalent to the finite family of rebased vertical
defects. This is the vertical part of the vertex correspondence under deletion. -/
noncomputable def interfaceComponents_rebasedRetainedVerticalEquiv
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep} ≃
      ↥(interfaceComponents_rebasedRetainedVerticalFamilySelected X keep) := by
  change {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep} ≃
    ↥(interfaceComponents_rebasedRetainedVerticalFamily X keep)
  let F := interfaceComponents_rebasedRetainedVerticalFamily X keep
  let f : {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep} →
      ↥F := fun d =>
    ⟨interfaceComponents_rebasedRetainedVerticalDefect X keep ⟨d.1, d.2⟩,
      Finset.mem_image.mpr ⟨⟨d.1, d.2⟩, Finset.mem_attach _ _, rfl⟩⟩
  let eRaw := Equiv.ofBijective f
    (by
      constructor
      · intro d e hde
        apply Subtype.ext
        have hraw := congrArg Subtype.val hde
        have hsrc := interfaceComponents_rebasedRetainedVerticalDefect_injective X keep hraw
        exact congrArg (fun z : ↥(interfaceRetainedVerticalDefects X keep) =>
          (⟨z.1, (Finset.mem_filter.mp z.2).1⟩ : ↥(X.verticalDefects))) hsrc
      · intro e
        rcases Finset.mem_image.mp e.2 with ⟨d, hd, hEq'⟩
        refine ⟨⟨⟨d.1, (Finset.mem_filter.mp d.2).1⟩, d.2⟩, ?_⟩
        apply Subtype.ext
        exact hEq')
  exact eRaw

/-- Transporting an axis defect across an equality of reference configurations preserves its
support field. -/
theorem interfaceAxisDefectCast_supportConfiguration
    {σ τ : Cube → Bool} (hστ : σ = τ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 σ) :
    (Equiv.cast (congrArg (fun s => AxisTorusDefect n Θ₁ Θ₂ 2 s) hστ) d).support = d.support := by
  cases hστ
  rfl

/-- The selected vertical-label equivalence preserves the physical two-square footprint. -/
theorem interfaceComponents_rebasedRetainedVerticalEquiv_footprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep}) :
    axisReferenceFootprint 2 φ.1
        (nbhd2 (axisSupportLift 2
          (interfaceComponents_rebasedRetainedVerticalEquiv X keep d).1.support)) =
      axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.1.support)) := by
  let dR : ↥(interfaceRetainedVerticalDefects X keep) := ⟨d.1.1, d.2⟩
  change axisReferenceFootprint 2 φ.1
      (nbhd2 (axisSupportLift 2
        (interfaceComponents_rebasedRetainedVerticalDefect X keep dR).support)) = _
  rw [interfaceComponents_rebasedRetainedVerticalDefect_support]

/-- Split a retained base-object label into its retained lower component or its retained
third-stage defect. -/
noncomputable def interfaceComponents_restrictedBaseObjectSplitEquiv
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {d : InterfaceBaseObject X.lower X.verticalDefects //
      keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)} ≃
      ({C : (historyOverlapGraph X.lower).ConnectedComponent //
        interfaceComponents_keepLower X keep C} ⊕
       {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep}) := by
  refine {
    toFun := ?_,
    invFun := ?_,
    left_inv := ?_,
    right_inv := ?_ }
  · intro d
    rcases d with ⟨d, hkeep⟩
    cases d with
    | inl C =>
        exact Sum.inl ⟨C, by
          change interfaceComponents_keepLower X keep C
          exact hkeep⟩
    | inr v =>
        refine Sum.inr ⟨v, Finset.mem_filter.mpr ⟨v.2, ⟨v.2, ?_⟩⟩⟩
        exact hkeep
  · intro d
    cases d with
    | inl C => exact ⟨Sum.inl C.1, C.2⟩
    | inr v =>
        have hvfilter := Finset.mem_filter.mp v.2
        let hKeepExists := hvfilter.2
        let hmem := Classical.choose hKeepExists
        have hkeep := Classical.choose_spec hKeepExists
        refine ⟨Sum.inr v.1, ?_⟩
        have hv : (Sum.inr v.1 : InterfaceBaseObject X.lower X.verticalDefects) =
            Sum.inr (⟨v.1.1, hmem⟩ : ↥(X.verticalDefects)) := by
          congr 1
        rw [← hv]
        exact hkeep
  · intro d
    rcases d with ⟨d, hkeep⟩
    cases d <;> rfl
  · intro d
    cases d with
    | inl C => rfl
    | inr v => rfl

/-- The retained base-object correspondence maps each old lower component through the component
equivalence and each old vertical state to its support-preserving rebase. -/
noncomputable def interfaceComponents_restrictedBaseObjectEquiv
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {d : InterfaceBaseObject X.lower X.verticalDefects //
      keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)} ≃
      InterfaceBaseObject
        (interfaceComponents_deletedLowerHistory X keep)
        (interfaceComponents_rebasedRetainedVerticalFamilySelected X keep) := by
  exact (interfaceComponents_restrictedBaseObjectSplitEquiv X keep).trans
    (Equiv.sumCongr
      (interfaceComponents_lowerDeletion_componentEquiv X keep)
      (interfaceComponents_rebasedRetainedVerticalEquiv X keep))

/-- On lower vertices, the retained base-object equivalence is exactly the component map. -/
theorem interfaceComponents_restrictedBaseObjectEquiv_inl
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (C : (historyOverlapGraph X.lower).ConnectedComponent)
    (hC : interfaceComponents_keepLower X keep C) :
    interfaceComponents_restrictedBaseObjectEquiv X keep ⟨Sum.inl C, hC⟩ =
      Sum.inl (interfaceComponents_lowerDeletion_componentEquiv X keep ⟨C, hC⟩) := by
  rfl

/-- On retained vertical vertices, the equivalence is exactly the individual defect rebase. -/
theorem interfaceComponents_restrictedBaseObjectEquiv_inr
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥(X.verticalDefects))
    (hd : d.1 ∈ interfaceRetainedVerticalDefects X keep)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d))) :
    interfaceComponents_restrictedBaseObjectEquiv X keep ⟨Sum.inr d, hkeep⟩ =
      Sum.inr (interfaceComponents_rebasedRetainedVerticalEquiv X keep ⟨d, hd⟩) := by
  rfl

/-- If a correspondence of base vertices preserves assigned footprints, it preserves the full
base overlap graph. This packages the union-of-overlap-relations step in the definition of
`interfaceBaseOverlapGraph` (§3.3.3 [`sec:interface-components`]).
-/
def interfaceBaseOverlapGraphIsoOfFootprintEquiv
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (h' : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F' : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h'.finalSurface))
    (e : InterfaceBaseObject h F ≃ InterfaceBaseObject h' F')
    (hfoot : ∀ d, interfaceBaseAssignedFootprint h F d =
      interfaceBaseAssignedFootprint h' F' (e d)) :
    interfaceBaseOverlapGraph h F ≃g interfaceBaseOverlapGraph h' F' where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧
        (interfaceBaseAssignedFootprint h' F' (e a) ∩
          interfaceBaseAssignedFootprint h' F' (e b)).Nonempty) ↔
      (a ≠ b ∧
        (interfaceBaseAssignedFootprint h F a ∩ interfaceBaseAssignedFootprint h F b).Nonempty)
    have hne : e a ≠ e b ↔ a ≠ b := e.injective.ne_iff
    rw [hfoot a, hfoot b]
    exact and_congr hne Iff.rfl

/-- The restricted base graph is carried to the deleted graph whenever the retained vertex map
preserves assigned footprints. This is the union-of-lower-and-vertical-overlaps step. -/
def interfaceBaseOverlapGraphInducedIsoOfFootprintEquiv
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (P : Set (InterfaceBaseObject h F))
    (h' : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F' : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h'.finalSurface))
    (e : {d : InterfaceBaseObject h F // d ∈ P} ≃ InterfaceBaseObject h' F')
    (hfoot : ∀ d, interfaceBaseAssignedFootprint h F d.1 =
      interfaceBaseAssignedFootprint h' F' (e d)) :
    (interfaceBaseOverlapGraph h F).induce P ≃g interfaceBaseOverlapGraph h' F' where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧
        (interfaceBaseAssignedFootprint h' F' (e a) ∩
          interfaceBaseAssignedFootprint h' F' (e b)).Nonempty) ↔
      (a.1 ≠ b.1 ∧
        (interfaceBaseAssignedFootprint h F a.1 ∩
          interfaceBaseAssignedFootprint h F b.1).Nonempty)
    have heq : e a = e b ↔ a.1 = b.1 :=
      e.injective.eq_iff.trans Subtype.ext_iff
    have hne : e a ≠ e b ↔ a.1 ≠ b.1 := not_congr heq
    rw [hfoot a, hfoot b]
    exact and_congr hne Iff.rfl

/- The vertical family over the retained output, re-expressed over the exact final-surface type
of the canonical selected lower history. -/
def interfaceComponents_selectedVerticalFamily
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2
      (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)).finalSurface) := by
  have hDelOut : (interfaceComponents_deletedLowerHistory X keep).finalSurface =
      interfaceRestrictedOutput X.lower X.verticalDefects keep := rfl
  let hEq := hDelOut.trans
    (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
  let e := Equiv.cast (congrArg (fun σ => AxisTorusDefect n Θ₁ Θ₂ 2 σ) hEq)
  exact (interfaceComponents_rebasedRetainedVerticalFamilySelected X keep).map e.toEmbedding

/-- Retained vertical labels, rebased after deletion and cast to the canonical selected lower
history, correspond bijectively to its third-stage family. -/
noncomputable def interfaceComponents_rebasedRetainedVerticalEquivSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {d : ↥(X.verticalDefects) // d.1 ∈ interfaceRetainedVerticalDefects X keep} ≃
      ↥(interfaceComponents_selectedVerticalFamily X keep) := by
  have hDelOut : (interfaceComponents_deletedLowerHistory X keep).finalSurface =
      interfaceRestrictedOutput X.lower X.verticalDefects keep := rfl
  let hEq := hDelOut.trans
    (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
  let eCast := Equiv.cast (congrArg (fun σ => AxisTorusDefect n Θ₁ Θ₂ 2 σ) hEq)
  let F := interfaceComponents_rebasedRetainedVerticalFamilySelected X keep
  let eMap : ↥F ≃ ↥(F.map eCast.toEmbedding) := {
    toFun := fun d => ⟨eCast d.1, Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩⟩
    invFun := fun d => ⟨eCast.symm d.1, by
      rcases Finset.mem_map.mp d.2 with ⟨a, ha, hEq'⟩
      have hval : eCast.symm d.1 = a := by
        apply eCast.injective
        simpa using hEq'.symm
      simpa [hval] using ha⟩
    left_inv := by intro d; apply Subtype.ext; simp
    right_inv := by intro d; apply Subtype.ext; simp }
  exact (interfaceComponents_rebasedRetainedVerticalEquiv X keep).trans eMap

/-- The canonical retained base-vertex correspondence, with the deleted lower history represented
by `sosSelectedTwoStepHistory` and its rebased vertical family. -/
noncomputable def interfaceComponents_restrictedBaseObjectEquivSelected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    {d : InterfaceBaseObject X.lower X.verticalDefects //
      keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)} ≃
      InterfaceBaseObject
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
        (interfaceComponents_selectedVerticalFamily X keep) :=
  (interfaceComponents_restrictedBaseObjectSplitEquiv X keep).trans
    (Equiv.sumCongr
      (interfaceComponents_lowerDeletion_componentEquiv X keep)
      (interfaceComponents_rebasedRetainedVerticalEquivSelected X keep))

/-- The canonical retained vertex correspondence preserves each assigned footprint: lower
footprints are preserved by the SOS induced-graph component equivalence; vertical footprints are
preserved because the rebase keeps the third-stage support on its two-square neighbourhood. -/
theorem interfaceComponents_restrictedBaseObjectEquivSelected_footprint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : {d : InterfaceBaseObject X.lower X.verticalDefects //
      keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)}) :
    interfaceBaseAssignedFootprint X.lower X.verticalDefects d.1 =
      interfaceBaseAssignedFootprint
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
        (interfaceComponents_selectedVerticalFamily X keep)
        (interfaceComponents_restrictedBaseObjectEquivSelected X keep d) := by
  rcases d with ⟨d, hd⟩
  cases d with
  | inl C =>
      change historyFootprint X.lower C =
        historyFootprint
          (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
          (interfaceComponents_lowerDeletion_componentEquiv X keep ⟨C, hd⟩)
      exact (interfaceComponents_lowerDeletion_componentEquiv_footprint X keep ⟨C, hd⟩).symm
  | inr v =>
      have hvkeep : v.1 ∈ interfaceRetainedVerticalDefects X keep :=
        Finset.mem_filter.mpr ⟨v.2, ⟨v.2, hd⟩⟩
      let d0 : {d : ↥(X.verticalDefects) //
          d.1 ∈ interfaceRetainedVerticalDefects X keep} := ⟨v, hvkeep⟩
      have hDelOut : (interfaceComponents_deletedLowerHistory X keep).finalSurface =
          interfaceRestrictedOutput X.lower X.verticalDefects keep := rfl
      let hEq := hDelOut.trans
        (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
      change axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 v.1.support)) =
        axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2
            (Equiv.cast (congrArg (fun σ => AxisTorusDefect n Θ₁ Θ₂ 2 σ) hEq)
              ((interfaceComponents_rebasedRetainedVerticalEquiv X keep d0).1)).support))
      rw [interfaceAxisDefectCast_supportConfiguration hEq]
      exact interfaceComponents_rebasedRetainedVerticalEquiv_footprint X keep d0

/-- The overlap graph after deleting any chosen base components is the graph induced on the
retained vertices, up to the retained vertex correspondence. The definition of the overlap
relation is the union of lower/lower and vertical-involving footprint intersections, so the
common assigned-footprint identity gives all cases (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceComponents_baseDeletion_overlapGraphIso
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (interfaceBaseOverlapGraph X.lower X.verticalDefects).induce
        {d | keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)} ≃g
      interfaceBaseOverlapGraph
        (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
        (interfaceComponents_selectedVerticalFamily X keep) := by
  let P : Set (InterfaceBaseObject X.lower X.verticalDefects) :=
    {d | keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)}
  let e := interfaceComponents_restrictedBaseObjectEquivSelected X keep
  have hfoot : ∀ d : {d : InterfaceBaseObject X.lower X.verticalDefects // d ∈ P},
      interfaceBaseAssignedFootprint X.lower X.verticalDefects d.1 =
        interfaceBaseAssignedFootprint
          (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
          (interfaceComponents_selectedVerticalFamily X keep) (e d) := by
    intro d
    exact interfaceComponents_restrictedBaseObjectEquivSelected_footprint X keep d
  exact interfaceBaseOverlapGraphInducedIsoOfFootprintEquiv X.lower X.verticalDefects P
    (sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep))
    (interfaceComponents_selectedVerticalFamily X keep) e hfoot

/-- Keeping one original connected component deletes every other vertex; the resulting base
overlap graph remains connected. This supplies the connected component used to package the
isolated history in the collection/history decomposition. -/
theorem interfaceComponents_singleComponentDeletion_graphConnected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseOverlapGraph
      (sosSelectedTwoStepHistory X.lower
        (interfaceComponents_keepLower X (fun D => D = C)))
      (interfaceComponents_selectedVerticalFamily X (fun D => D = C))).Connected := by
  let G := interfaceBaseOverlapGraph X.lower X.verticalDefects
  let keep : G.ConnectedComponent → Prop := fun D => D = C
  let P : Set (InterfaceBaseObject X.lower X.verticalDefects) :=
    {d | keep (G.connectedComponentMk d)}
  have hP : P = C.supp := by
    ext d
    change G.connectedComponentMk d = C ↔ d ∈ C.supp
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff C d).symm
  have hSource : (G.induce P).Connected := by
    rw [hP]
    exact C.connected_toSimpleGraph
  exact (interfaceComponents_baseDeletion_overlapGraphIso X keep).connected_iff.mp hSource

end
end TiltedIsing.Impl.Interface

end
