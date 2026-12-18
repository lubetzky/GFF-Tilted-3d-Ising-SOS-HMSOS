-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarComponent
public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarComponentConfinement
public import TiltedIsing.Impl.Sos.PlanarHistoryComponentDeletion
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode
public import TiltedIsing.Impl.Sos.ReconstructionComponents
public import TiltedIsing.Impl.Sos.MixedEnvelopesEnlargedExpansion
public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel

import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingLower
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletionGraph

/-! # Both physical SOS displacements have one carrier
§6.4 [`sec:sos-physical-limit`]. Base components retain every changing defect;
regrouping into enlarged components does not split them.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open SimpleGraph
open scoped Classical
noncomputable section
local instance columnNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Common base and enlarged carriers of both displacements on every
periodic history, including a cancellation of the two stage displacements. -/
theorem sosColumnCarrier_periodic
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hc : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0) :
    ∃ C : (historyOverlapGraph h).ConnectedComponent,
      columnReferenceFace φ.1 z ∈ TiltedIsing.Impl.Interface.historyFootprint h C ∧
      ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
        C ∈ A.supp ∧
        sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
          sosEnlargedComponentUnion B h A ∧
        ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
          d ∈ C.supp ∧ d ∈ sosReconstructionDefects B h A := by
  obtain ⟨M,hM⟩ := φ.property
  have hgφ := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  obtain ⟨N,hN⟩ := h.finalPeriodic
  have hgS := graphConfiguration_of_verticalAntitone h.finalSurface
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N h.finalSurface hN 2) h.finalSos
  have hc' : (∃ k : ℤ, h.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k)) ∨
      (∃ k : ℤ, h.finalSurface (z.1,z.2,k) ≠ h.intermediate (z.1,z.2,k)) := by
    rcases hc with hc | hc
    · exact Or.inl ((sosPhysicalDisplacement_ne_zero_iff _ _ h.intermediateHmsos.1 hgφ z).mp hc)
    · exact Or.inr ((sosPhysicalDisplacement_ne_zero_iff _ _ hgS h.intermediateHmsos.1 z).mp hc)
  obtain ⟨C,⟨hq,hC⟩,_⟩ := sosColumnComponent h z hc'
  let A := (sosEnlargedOverlapGraph B h).connectedComponentMk C
  have hCA : C ∈ A.supp := (A.mem_supp_iff C).mpr rfl
  refine ⟨C,hq,A,hCA,?_,?_⟩
  · apply sosEnlargedComponentUnion_contains_base B h A C hCA
    have ht : sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
        (sosStackCoverComponentPeriodicTiles h C : Set (PeriodicTile n Θ₁ Θ₂)) := by
      rw [sosSmallLocality_componentTiles_eq_faces]
      exact ⟨_,hq,rfl⟩
    exact ht
  · intro d hd
    have hdC := hC d hd
    refine ⟨hdC,?_⟩
    change (sosEnlargedOverlapGraph B h).connectedComponentMk
      ((historyOverlapGraph h).connectedComponentMk d) = A
    rw [(C.mem_supp_iff d).mp hdC]

/-- Deleting every history component except the carrier leaves both stages
unchanged on the selected physical column. This is the component-selection
step used when confinement is stated for a component of an arbitrary history
(§6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_deleteOtherComponents
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hc : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0) :
    ∃ C : (historyOverlapGraph h).ConnectedComponent,
      ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
        C ∈ A.supp ∧
        sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
          sosEnlargedComponentUnion B h A ∧
        ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
          (∀ k : ℤ, h.intermediate (z.1,z.2,k) = h'.intermediate (z.1,z.2,k)) ∧
          (∀ k : ℤ, h.finalSurface (z.1,z.2,k) = h'.finalSurface (z.1,z.2,k)) := by
  obtain ⟨C, _, A, hCA, hqA, hall⟩ := sosColumnCarrier_periodic B h z hc
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun D => D = C
  have hcarried := sosCarriedComponents.{0} h
  obtain ⟨h', _, hinter, _, hfinal, _, _⟩ := hcarried.2.2.1 keep
  refine ⟨C, A, hCA, hqA, h', ?_, ?_⟩
  · intro k
    let c : Cube := (z.1,z.2,k)
    have hretain : ∀ d ∈ h.outerDefects,
        d.configuration c ≠ φ.1 c → d ∈ sosSelectedOuterSubfamily h keep := by
      intro d hd hchange
      let a : HistoryOuterDefect h := ⟨d, hd⟩
      have hcol : historyDefectChangesColumn h z (Sum.inl a) := by
        simp [historyDefectChangesColumn, a]
        exact ⟨k, hchange⟩
      have hmember := hall (Sum.inl a) hcol
      have hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inl a)) := by
        change (historyOverlapGraph h).connectedComponentMk (Sum.inl a) = C
        exact (C.mem_supp_iff (Sum.inl a)).mp hmember.1
      exact Finset.mem_filter.mpr ⟨hd, ⟨hd, hkeep⟩⟩
    rw [h.intermediateIsPatch, hinter]
    symm
    exact combineAxisDefectSubfamily_eq_of_changesRetained h.outerDefects
      (sosSelectedOuterSubfamily h keep) h.outerSeparated
      (sosSelectedOuterSubfamily_separated h keep) (Finset.filter_subset _ _) c hretain
  · intro k
    rw [hfinal]
    apply interfaceComponents_selectedFinal_eq_on_column h keep z
    intro d hd
    have hd' := hall d hd
    change (historyOverlapGraph h).connectedComponentMk d = C
    exact (C.mem_supp_iff d).mp hd'.1

/-- After retaining one base history component, its actual enlarged pattern
is exactly the enlarged summand of the retained history. -/
theorem sosColumnCarrier_isolatedSummandIncluded
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosEnlargedSummandIncluded B (sosSelectedTwoStepHistory h (fun D => D = C))
      (sosEnlargedComponentPattern B h C) := by
  let h' := sosSelectedTwoStepHistory h (fun D => D = C)
  let C' := sosEnlargedIsolatedComponent h C
  letI : Subsingleton (historyOverlapGraph h').ConnectedComponent :=
    (sosGrouping_singleComponent_connected h C).preconnected.subsingleton_connectedComponent
  constructor
  · refine ⟨⟨C'⟩, ?_⟩
    letI : Nonempty (historyOverlapGraph h').ConnectedComponent := ⟨C'⟩
    exact SimpleGraph.Connected.of_subsingleton
  · have hpattern : sosEnlargedComponentPattern B h' C' =
        sosEnlargedComponentPattern B h C :=
      sosEnlargedComponentPattern_isolation B h C
    change sosEnlargedHistoryUnion B h' =
      (sosEnlargedComponentPattern B h C : Set (PeriodicTile n Θ₁ Θ₂))
    unfold sosEnlargedHistoryUnion
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨D, hq⟩
      have hD : D = C' := Subsingleton.elim D C'
      subst D
      rw [hpattern] at hq
      exact hq
    · intro hq
      exact ⟨C', by rw [hpattern]; exact hq⟩

/-- Components of the selected base-defect graph correspond exactly to the original
components retained by `keep`. This is the graph-level input for deleting whole base
components before applying a confinement estimate. -/
noncomputable def sosColumnCarrier_selectedBaseComponentEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    {C : (historyOverlapGraph h).ConnectedComponent // keep C} ≃
      (historyOverlapGraph (sosSelectedTwoStepHistory h keep)).ConnectedComponent := by
  let eOld := Equiv.ofBijective
    (TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld h keep)
    ⟨TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_injective h keep,
      TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_surjective h keep⟩
  exact eOld.symm.trans (sosGrouping_selectedGraphIso h keep).connectedComponentEquiv

/-- Whole-component deletion preserves the physical footprint of the corresponding base
component. The induced defect graph is identified by `sosCarriedComponents`' selection
clause, and each retained defect keeps its assigned footprint. -/
theorem sosColumnCarrier_selectedBaseComponentEquiv_footprint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    Interface.historyFootprint (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =
      Interface.historyFootprint h C.1 := by
  classical
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := TiltedIsing.Impl.Interface.interfaceSelectedLowerGraphInclusion h keep
  let iso := sosGrouping_selectedGraphIso h keep
  let eOld := Equiv.ofBijective
    (TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld h keep)
    ⟨TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_injective h keep,
      TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_surjective h keep⟩
  let cI := eOld.symm C
  let D := iso.connectedComponentEquiv cI
  change Interface.historyFootprint (sosSelectedTwoStepHistory h keep) D =
    Interface.historyFootprint h C.1
  ext q
  simp only [Interface.historyFootprint, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨d, hd, hqd⟩
    let a := iso.symm d
    have hpre : GI.connectedComponentMk a = cI := by
      apply (SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map
        (φ := iso) (C := cI)).mpr
      change (historyOverlapGraph (sosSelectedTwoStepHistory h keep)).connectedComponentMk d =
        cI.map iso
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff D d).mp hd
    have hmap : eOld (GI.connectedComponentMk a) = C :=
      (congrArg eOld hpre).trans (eOld.apply_symm_apply C)
    have hdc : G.connectedComponentMk a.1 = C.1 := by
      have hh := congrArg Subtype.val hmap
      change (GI.connectedComponentMk a).map inc = C.1 at hh
      rw [SimpleGraph.ConnectedComponent.map_mk] at hh
      exact hh
    have hsource : a.1 ∈ C.1.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 a.1).mpr hdc
    have hfp := sosGrouping_selectedDefectEquiv_footprint h keep a
    have hqd' : q ∈ Interface.historyAssignedFootprint
        (sosSelectedTwoStepHistory h keep) (iso a) := by
      rw [iso.apply_symm_apply]
      exact hqd
    exact ⟨a.1, hsource, (congrArg (fun X => q ∈ X) hfp).mp hqd'⟩
  · rintro ⟨d, hd, hqd⟩
    have hdc : G.connectedComponentMk d = C.1 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd
    have hdS : d ∈ S := by
      change keep (G.connectedComponentMk d)
      rw [hdc]
      exact C.2
    let a : {d : HistoryDefect h // d ∈ S} := ⟨d, hdS⟩
    have hmap : eOld (GI.connectedComponentMk a) = C := by
      apply Subtype.ext
      change (GI.connectedComponentMk a).map inc = C.1
      rw [SimpleGraph.ConnectedComponent.map_mk]
      exact hdc
    have hpre : GI.connectedComponentMk a = cI :=
      eOld.injective (hmap.trans (eOld.apply_symm_apply C).symm)
    have htarget : iso a ∈ D.supp := by
      exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp).mpr hpre
    have hfp := sosGrouping_selectedDefectEquiv_footprint h keep a
    have hqd' : q ∈ Interface.historyAssignedFootprint
        (sosSelectedTwoStepHistory h keep) (iso a) :=
      (congrArg (fun X => q ∈ X) hfp).mpr hqd
    exact ⟨iso a, htarget, hqd'⟩

/-- A retained defect in a base component is carried to the corresponding component of the
selected history. This is the support-level part of the enlarged-graph deletion isomorphism. -/
theorem sosColumnCarrier_selectedBaseComponentEquiv_mem
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (d : HistoryDefect h) (hd : d ∈ C.1.supp) :
    sosGrouping_selectedDefectEquiv h keep
        ⟨d, by
          change keep ((historyOverlapGraph h).connectedComponentMk d)
          rw [(C.1.mem_supp_iff d).mp hd]
          exact C.2⟩ ∈
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C).supp := by
  classical
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := TiltedIsing.Impl.Interface.interfaceSelectedLowerGraphInclusion h keep
  let iso := sosGrouping_selectedGraphIso h keep
  let eOld := Equiv.ofBijective
    (TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld h keep)
    ⟨TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_injective h keep,
      TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_surjective h keep⟩
  let cI := eOld.symm C
  let D := iso.connectedComponentEquiv cI
  change iso
      (⟨d, by
        change keep (G.connectedComponentMk d)
        rw [(C.1.mem_supp_iff d).mp hd]
        exact C.2⟩ : {d : HistoryDefect h // d ∈ S}) ∈ D.supp
  apply (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp).mpr
  have hdc : G.connectedComponentMk d = C.1 :=
    (C.1.mem_supp_iff d).mp hd
  have hmap : eOld (GI.connectedComponentMk
      (⟨d, by change keep (G.connectedComponentMk d); rw [hdc]; exact C.2⟩ :
        {d : HistoryDefect h // d ∈ S})) = C := by
    apply Subtype.ext
    change (GI.connectedComponentMk _).map inc = C.1
    rw [SimpleGraph.ConnectedComponent.map_mk]
    exact hdc
  have hpre : GI.connectedComponentMk
      (⟨d, by change keep (G.connectedComponentMk d); rw [hdc]; exact C.2⟩ :
        {d : HistoryDefect h // d ∈ S}) = cI :=
    eOld.injective (hmap.trans (eOld.apply_symm_apply C).symm)
  exact hpre

/-- Conversely, every defect in the corresponding selected component comes from the original
base component. Together with `sosColumnCarrier_selectedBaseComponentEquiv_mem`, this identifies
the restricted enlarged-overlap vertex sets exactly. -/
theorem sosColumnCarrier_selectedBaseComponentEquiv_mem_back
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (d : HistoryDefect (sosSelectedTwoStepHistory h keep))
    (hd : d ∈ (sosColumnCarrier_selectedBaseComponentEquiv h keep C).supp) :
    ((sosGrouping_selectedDefectEquiv h keep).symm d).1 ∈ C.1.supp := by
  classical
  let G := historyOverlapGraph h
  let S : Set (HistoryDefect h) := {d | keep (G.connectedComponentMk d)}
  let GI := G.induce S
  let inc := TiltedIsing.Impl.Interface.interfaceSelectedLowerGraphInclusion h keep
  let iso := sosGrouping_selectedGraphIso h keep
  let eOld := Equiv.ofBijective
    (TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld h keep)
    ⟨TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_injective h keep,
      TiltedIsing.Impl.Interface.interfaceSelectedInducedComponentToOld_surjective h keep⟩
  let cI := eOld.symm C
  let D := iso.connectedComponentEquiv cI
  let a := (sosGrouping_selectedDefectEquiv h keep).symm d
  have haD : d ∈ D.supp := by
    change d ∈ (sosColumnCarrier_selectedBaseComponentEquiv h keep C).supp at hd
    exact hd
  have hpre : GI.connectedComponentMk a = cI := by
    apply (SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map
      (φ := iso) (C := cI)).mpr
    change (historyOverlapGraph (sosSelectedTwoStepHistory h keep)).connectedComponentMk d =
      cI.map iso
    exact (D.mem_supp_iff d).mp haD
  have hmap : eOld (GI.connectedComponentMk a) = C :=
    (congrArg eOld hpre).trans (eOld.apply_symm_apply C)
  have hdc : G.connectedComponentMk a.1 = C.1 := by
    have hh := congrArg Subtype.val hmap
    change (GI.connectedComponentMk a).map inc = C.1 at hh
    rw [SimpleGraph.ConnectedComponent.map_mk] at hh
    exact hh
  exact (C.1.mem_supp_iff a.1).mpr hdc

/-- Component excess is unchanged by deleting the other base components. Each retained member's
isolated step excess is preserved by the selection equivalence, and the graph isomorphism
matches exactly the component-supported members. -/
theorem sosColumnCarrier_selectedBaseComponentEquiv_excess
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    sosComponentTotalExcess (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =
      sosComponentTotalExcess h C.1 := by
  classical
  let h' := sosSelectedTwoStepHistory h keep
  let D := sosColumnCarrier_selectedBaseComponentEquiv h keep C
  let e := sosGrouping_selectedDefectEquiv h keep
  rw [sosComponentTotalExcess_eq_sum_memberExcess,
    sosComponentTotalExcess_eq_sum_memberExcess]
  unfold sosComponentMemberExcessSum
  let f : HistoryDefect h' → ℝ := fun d =>
    if d ∈ D.supp then sosHistoryMemberExcess h' d else 0
  calc
    (∑ d : HistoryDefect h', if d ∈ D.supp then sosHistoryMemberExcess h' d else 0) =
        ∑ a : SosGroupingSelectedIndex h keep, f (e a) := (e.sum_comp f).symm
    _ = ∑ a : SosGroupingSelectedIndex h keep,
        (if a.1 ∈ C.1.supp then sosHistoryMemberExcess h a.1 else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hmem : e a ∈ D.supp ↔ a.1 ∈ C.1.supp := by
        constructor
        · intro hd
          have hback := sosColumnCarrier_selectedBaseComponentEquiv_mem_back h keep C (e a) hd
          have he : ((sosGrouping_selectedDefectEquiv h keep).symm (e a)).1 = a.1 := by
            dsimp [e]
            simp
          exact he ▸ hback
        · intro hd
          have hforward := sosColumnCarrier_selectedBaseComponentEquiv_mem h keep C a.1 hd
          simpa [e] using hforward
      change (if e a ∈ D.supp then sosHistoryMemberExcess h' (e a) else 0) =
        (if a.1 ∈ C.1.supp then sosHistoryMemberExcess h a.1 else 0)
      by_cases haC : a.1 ∈ C.1.supp
      · have heD : e a ∈ D.supp := hmem.mpr haC
        have hEx := sosGrouping_selectedMember_excess h keep a
        simpa [heD, haC, h', e] using hEx
      · have heD : e a ∉ D.supp := fun hd => haC (hmem.mp hd)
        simp [heD, haC]
    _ = ∑ d : HistoryDefect h, if d ∈ C.1.supp then sosHistoryMemberExcess h d else 0 := by
      unfold SosGroupingSelectedIndex
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun d : HistoryDefect h => keep ((historyOverlapGraph h).connectedComponentMk d)))
        (by simp) (fun d => if d ∈ C.1.supp then sosHistoryMemberExcess h d else 0),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hC : d ∈ C.1.supp
      · have hk : keep ((historyOverlapGraph h).connectedComponentMk d) := by
          rw [(C.1.mem_supp_iff d).mp hC]
          exact C.2
        simp [hC, hk]
      · simp [hC]

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Deleting other base components preserves the periodic tile footprint of the retained
component. -/
theorem sosColumnCarrier_selectedBaseComponentEquiv_tiles {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    sosStackCoverComponentPeriodicTiles (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =
      sosStackCoverComponentPeriodicTiles h C.1 := by
  unfold sosStackCoverComponentPeriodicTiles sosStackCoverComponentFaceTiles
  rw [sosColumnCarrier_selectedBaseComponentEquiv_footprint]

/-- An outer normal-and-slot incidence survives a component selection. -/
def sosColumnCarrier_selectedOuterOccurrence
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (i : SosStackCoverOuterOccurrence h C.1) :
    SosStackCoverOuterOccurrence (sosSelectedTwoStepHistory h keep)
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C) := by
  let d := i.1.1
  have hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inl d)) := by
    rw [(C.1.mem_supp_iff (Sum.inl d)).mp i.2.1]
    exact C.2
  let d' : HistoryOuterDefect (sosSelectedTwoStepHistory h keep) :=
    ⟨d.1, Finset.mem_filter.mpr ⟨d.2, ⟨d.2, hkeep⟩⟩⟩
  refine ⟨(d', i.1.2), ?_⟩
  constructor
  · have hm := sosColumnCarrier_selectedBaseComponentEquiv_mem h keep C
      (Sum.inl d) i.2.1
    simpa [d', sosGrouping_selectedDefectEquiv, sosGrouping_selectedDefectMap] using hm
  · simpa [d'] using i.2.2

/-- Outer physical face slices are unchanged by selection. -/
theorem sosColumnCarrier_selectedOuterOccurrence_faces
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (i : SosStackCoverOuterOccurrence h C.1) :
    sosStackCoverOccurrenceFaces
        (Sum.inl (sosColumnCarrier_selectedOuterOccurrence h keep C i)) =
      sosStackCoverOccurrenceFaces (Sum.inl i) := rfl

/-- Every outer occurrence in the selected component is the image of an original one. -/
theorem sosColumnCarrier_selectedOuterOccurrence_surjective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    Function.Surjective (sosColumnCarrier_selectedOuterOccurrence h keep C) := by
  classical
  intro j
  let d' := j.1.1
  obtain ⟨hd, hkeep⟩ := Finset.mem_filter.mp d'.2
  let d : HistoryOuterDefect h := ⟨d'.1, hd⟩
  have hsel : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inl d)) := hkeep.2
  let a : SosGroupingSelectedIndex h keep := ⟨Sum.inl d, hsel⟩
  let e := sosGrouping_selectedDefectEquiv h keep
  have he : e a = Sum.inl d' := by
    change sosGrouping_selectedDefectMap h keep a = Sum.inl d'
    rfl
  have hback := sosColumnCarrier_selectedBaseComponentEquiv_mem_back h keep C
    (Sum.inl d') j.2.1
  have hsource : Sum.inl d ∈ C.1.supp := by
    have hsub : e.symm (Sum.inl d') = a :=
      e.injective ((e.apply_symm_apply (Sum.inl d')).trans he.symm)
    have hinv : (e.symm (Sum.inl d')).1 = Sum.inl d := congrArg Subtype.val hsub
    rw [hinv] at hback
    exact hback
  let i : SosStackCoverOuterOccurrence h C.1 :=
    ⟨(d, j.1.2), ⟨hsource, by simpa [d] using j.2.2⟩⟩
  refine ⟨i, ?_⟩
  apply Subtype.ext
  rfl

/-- An inner normal-and-slot incidence survives a component selection and rebasing. -/
def sosColumnCarrier_selectedInnerOccurrence
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (i : SosStackCoverInnerOccurrence h C.1) :
    SosStackCoverInnerOccurrence (sosSelectedTwoStepHistory h keep)
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C) := by
  let g := i.1.1
  have hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g)) := by
    rw [(C.1.mem_supp_iff (Sum.inr g)).mp i.2.1]
    exact C.2
  let gs : SosSelectedInnerIndex h keep := ⟨g, hkeep⟩
  let g' := sosGrouping_selectedInner h keep gs
  refine ⟨(g', i.1.2), ?_⟩
  constructor
  · have hm := sosColumnCarrier_selectedBaseComponentEquiv_mem h keep C
      (Sum.inr g) i.2.1
    simpa [gs, g', sosGrouping_selectedDefectEquiv, sosGrouping_selectedDefectMap] using hm
  · have hs : g'.1.support = g.1.support :=
      sosSelectedInnerRebaseIndex_support h keep gs
    simpa only [axisDefectStackCoverSlots, hs] using i.2.2

/-- The inner incidence face slice itself is preserved under the component selection. -/
theorem sosColumnCarrier_selectedInnerOccurrence_faces
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (i : SosStackCoverInnerOccurrence h C.1) :
    sosStackCoverOccurrenceFaces
        (Sum.inr (sosColumnCarrier_selectedInnerOccurrence h keep C i)) =
      sosStackCoverOccurrenceFaces (Sum.inr i) := by
  let g := i.1.1
  have hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g)) := by
    rw [(C.1.mem_supp_iff (Sum.inr g)).mp i.2.1]
    exact C.2
  have hf := sosGrouping_selectedInnerFootprint h keep ⟨g, hkeep⟩
  exact congrArg (fun A : Set OrientedReferenceFace =>
    {q | q ∈ A ∩ orientedReferenceFaces φ.1 ∧
      q.1.2 = sosInnerPieceNormal i.1.2.2 ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) =
        i.1.2.1}) hf

/-- Every inner occurrence in the selected component is the image of an original one. -/
theorem sosColumnCarrier_selectedInnerOccurrence_surjective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    Function.Surjective (sosColumnCarrier_selectedInnerOccurrence h keep C) := by
  classical
  intro j
  let h' := sosSelectedTwoStepHistory h keep
  let g' := j.1.1
  obtain ⟨gs, _, hgs⟩ := Finset.mem_image.mp (show g'.1 ∈
      sosSelectedRebasedInnerFamily h keep by
        change g'.1 ∈ h'.innerDefects
        exact g'.2)
  let g : HistoryInnerDefect h := gs.1
  have hg' : sosGrouping_selectedInner h keep gs = g' := by
    exact Subtype.ext hgs
  let a : SosGroupingSelectedIndex h keep := ⟨Sum.inr g, gs.2⟩
  let e := sosGrouping_selectedDefectEquiv h keep
  have he : e a = Sum.inr g' := by
    change Sum.inr (sosGrouping_selectedInner h keep gs) = Sum.inr g'
    exact congrArg Sum.inr hg'
  have hback := sosColumnCarrier_selectedBaseComponentEquiv_mem_back h keep C
    (Sum.inr g') j.2.1
  have hsource : Sum.inr g ∈ C.1.supp := by
    have hsub : e.symm (Sum.inr g') = a :=
      e.injective ((e.apply_symm_apply (Sum.inr g')).trans he.symm)
    have hinv : (e.symm (Sum.inr g')).1 = Sum.inr g := congrArg Subtype.val hsub
    rw [hinv] at hback
    exact hback
  have hslot : j.1.2.1 ∈ axisDefectStackCoverSlots g.1 := by
    have hs : g'.1.support = g.1.support := by
      have hh := congrArg
        (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep) => d.support) hgs
      calc
        g'.1.support = (sosSelectedInnerRebaseIndex h keep gs).support := hh.symm
        _ = g.1.support := by
          simpa [g] using sosSelectedInnerRebaseIndex_support h keep gs
    have hslots : axisDefectStackCoverSlots g'.1 = axisDefectStackCoverSlots g.1 := by
      ext q
      simp [axisDefectStackCoverSlots, hs]
    exact hslots ▸ j.2.2
  let i : SosStackCoverInnerOccurrence h C.1 := ⟨(g, j.1.2), ⟨hsource, hslot⟩⟩
  refine ⟨i, ?_⟩
  apply Subtype.ext
  let gs' : SosSelectedInnerIndex h keep := ⟨i.1.1, by
    rw [(C.1.mem_supp_iff (Sum.inr i.1.1)).mp i.2.1]
    exact C.2⟩
  have hgs' : gs' = gs := Subtype.ext rfl
  change (sosGrouping_selectedInner h keep gs', i.1.2) = j.1
  rw [hgs', hg']

/-- The exact range of nonempty stack-cover pieces is preserved by deletion. The proof tracks
outer and inner incidences separately and uses the support-preserving inner rebase. -/
theorem sosColumnCarrier_selectedPieceOccurrenceRange
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    Set.range (fun i : SosStackCoverActualPieceIndex h C.1 =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) =
      Set.range (fun j : SosStackCoverActualPieceIndex
          (sosSelectedTwoStepHistory h keep)
          (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) := by
  classical
  let h' := sosSelectedTwoStepHistory h keep
  let D := sosColumnCarrier_selectedBaseComponentEquiv h keep C
  ext T
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i =>
      have hf := sosColumnCarrier_selectedOuterOccurrence_faces h keep C i.1
      have he := sosOccurrenceTiles_eq_of_faces_eq
        (Sum.inl (sosColumnCarrier_selectedOuterOccurrence h keep C i.1))
        (Sum.inl i.1) hf
      let j : SosStackCoverActualOuterPieceIndex h' D :=
        ⟨sosColumnCarrier_selectedOuterOccurrence h keep C i.1, he.symm ▸ i.2⟩
      exact ⟨Sum.inl j, congrArg (Finset.image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) he⟩
    | inr i =>
      have hf := sosColumnCarrier_selectedInnerOccurrence_faces h keep C i.1
      have he := sosOccurrenceTiles_eq_of_faces_eq
        (Sum.inr (sosColumnCarrier_selectedInnerOccurrence h keep C i.1))
        (Sum.inr i.1) hf
      let j : SosStackCoverActualInnerPieceIndex h' D :=
        ⟨sosColumnCarrier_selectedInnerOccurrence h keep C i.1, he.symm ▸ i.2⟩
      exact ⟨Sum.inr j, by
        simpa only [sosStackCoverActualPieceCandidate] using congrArg (Finset.image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) he⟩
  · rintro ⟨j, rfl⟩
    cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := sosColumnCarrier_selectedOuterOccurrence_surjective h keep C j.1
      have hf : sosStackCoverOccurrenceFaces (Sum.inl i) =
          sosStackCoverOccurrenceFaces (Sum.inl j.1) := by
        exact (sosColumnCarrier_selectedOuterOccurrence_faces h keep C i).symm.trans
          (congrArg (fun x => sosStackCoverOccurrenceFaces (Sum.inl x)) hi)
      have he := sosOccurrenceTiles_eq_of_faces_eq (Sum.inl i) (Sum.inl j.1) hf
      let a : SosStackCoverActualOuterPieceIndex h C.1 := ⟨i, he ▸ j.2⟩
      refine ⟨Sum.inl a, ?_⟩
      simpa only [sosStackCoverActualPieceCandidate] using congrArg (Finset.image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) he
    | inr j =>
      obtain ⟨i, hi⟩ := sosColumnCarrier_selectedInnerOccurrence_surjective h keep C j.1
      have hf : sosStackCoverOccurrenceFaces (Sum.inr i) =
          sosStackCoverOccurrenceFaces (Sum.inr j.1) := by
        exact (sosColumnCarrier_selectedInnerOccurrence_faces h keep C i).symm.trans
          (congrArg (fun x => sosStackCoverOccurrenceFaces (Sum.inr x)) hi)
      have he := sosOccurrenceTiles_eq_of_faces_eq (Sum.inr i) (Sum.inr j.1) hf
      let a : SosStackCoverActualInnerPieceIndex h C.1 := ⟨i, he ▸ j.2⟩
      refine ⟨Sum.inr a, ?_⟩
      simpa only [sosStackCoverActualPieceCandidate] using congrArg (Finset.image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) he

/-- The enlarged pattern of a retained base component is intrinsic under deletion: its base
footprint, allocated excess, and actual piece range are all preserved. -/
theorem sosColumnCarrier_selectedComponentPattern_eq {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    sosEnlargedComponentPattern B (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =
      sosEnlargedComponentPattern B h C.1 := by
  exact (sosEnlargedComponentPattern_eq_of_data_eq B h
    (sosSelectedTwoStepHistory h keep) C.1
    (sosColumnCarrier_selectedBaseComponentEquiv h keep C)
    (sosColumnCarrier_selectedBaseComponentEquiv_tiles B h keep C).symm
    (sosColumnCarrier_selectedBaseComponentEquiv_excess h keep C).symm
    (sosPieceRange_eq_of_occurrenceRange_eq h
      (sosSelectedTwoStepHistory h keep) C.1
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C)
      (sosColumnCarrier_selectedPieceOccurrenceRange h keep C))).symm

/-- The enlarged overlap graph on the retained base components is isomorphic to the graph of
the selected history. Its adjacency is preserved because each retained component's actual
enlarged pattern is unchanged. -/
noncomputable def sosColumnCarrier_selectedEnlargedGraphIso {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    ((sosEnlargedOverlapGraph B h).induce {C | keep C}) ≃g
      sosEnlargedOverlapGraph B (sosSelectedTwoStepHistory h keep) where
  toEquiv := sosColumnCarrier_selectedBaseComponentEquiv h keep
  map_rel_iff' := by
    intro C D
    change
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C ≠
          sosColumnCarrier_selectedBaseComponentEquiv h keep D ∧
        (sosEnlargedComponentPattern B (sosSelectedTwoStepHistory h keep)
            (sosColumnCarrier_selectedBaseComponentEquiv h keep C) ∩
          sosEnlargedComponentPattern B (sosSelectedTwoStepHistory h keep)
            (sosColumnCarrier_selectedBaseComponentEquiv h keep D)).Nonempty) ↔
      (C.1 ≠ D.1 ∧
        (sosEnlargedComponentPattern B h C.1 ∩
          sosEnlargedComponentPattern B h D.1).Nonempty)
    rw [sosColumnCarrier_selectedComponentPattern_eq B h keep C,
      sosColumnCarrier_selectedComponentPattern_eq B h keep D]
    have heq :
        sosColumnCarrier_selectedBaseComponentEquiv h keep C ≠
          sosColumnCarrier_selectedBaseComponentEquiv h keep D ↔ C.1 ≠ D.1 := by
      constructor
      · intro hn he
        exact hn (congrArg (sosColumnCarrier_selectedBaseComponentEquiv h keep)
          (Subtype.ext he))
      · intro hn he
        exact hn (congrArg Subtype.val
          ((sosColumnCarrier_selectedBaseComponentEquiv h keep).injective he))
    exact and_congr heq Iff.rfl

/-- Selecting exactly the base components of an enlarged component makes its reconstruction
pattern the full enlarged summand of the selected history. -/
theorem sosColumnCarrier_selectedEnlargedSummandIncluded {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    sosEnlargedSummandIncluded B
      (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp))
      (sosReconstructionPattern B h A) := by
  classical
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun C => C ∈ A.supp
  let h' := sosSelectedTwoStepHistory h keep
  let e := sosColumnCarrier_selectedBaseComponentEquiv h keep
  let G := sosColumnCarrier_selectedEnlargedGraphIso B h keep
  have hUnion : sosEnlargedHistoryUnion B h' = sosEnlargedComponentUnion B h A := by
    unfold sosEnlargedHistoryUnion sosEnlargedComponentUnion
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨D, hq⟩
      let C : {C : (historyOverlapGraph h).ConnectedComponent // keep C} := e.symm D
      have hD : e C = D := e.apply_symm_apply D
      have hpat := sosColumnCarrier_selectedComponentPattern_eq B h keep C
      rw [← hD, hpat] at hq
      exact ⟨C.1, C.2, hq⟩
    · rintro ⟨C, hC, hq⟩
      let C' : {C : (historyOverlapGraph h).ConnectedComponent // keep C} := ⟨C, hC⟩
      refine ⟨e C', ?_⟩
      have hpat := sosColumnCarrier_selectedComponentPattern_eq B h keep C'
      rw [hpat]
      exact hq
  have hconn : SosEnlargedGraphConnected (sosEnlargedOverlapGraph B h') := by
    constructor
    · obtain ⟨C, hC⟩ := A.nonempty_supp
      exact ⟨e ⟨C, hC⟩⟩
    · exact G.connected_iff.mp A.connected_toSimpleGraph
  constructor
  · exact hconn
  · change sosEnlargedHistoryUnion B h' =
      (sosReconstructionPattern B h A : Set (PeriodicTile n Θ₁ Θ₂))
    rw [hUnion]
    simp [sosReconstructionPattern]

/-- Deleting every base component outside an enlarged component preserves both
spin states on each column carried by that enlarged component. The carrier
assertion for every changing defect is obtained from
`lem:sos-carried-components` and the disjoint enlarged-component decomposition
(the proof of Lemma 3.16 [`lem:sos-carried-components`]; §6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_deleteOtherComponents_of_carried
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) (z : Square)
    (hcarried : ∀ d : HistoryDefect h,
      historyDefectChangesColumn h z d →
        (historyOverlapGraph h).connectedComponentMk d ∈ A.supp) :
    (∀ k : ℤ,
      h.intermediate (z.1,z.2,k) =
        (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)).intermediate (z.1,z.2,k)) ∧
    (∀ k : ℤ,
      h.finalSurface (z.1,z.2,k) =
        (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)).finalSurface (z.1,z.2,k)) := by
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun C => C ∈ A.supp
  letI : DecidablePred keep := fun C => Classical.propDecidable (keep C)
  obtain ⟨h', _, hinter, _, hfinal, _, _⟩ :=
    (sosCarriedComponents.{0} h).2.2.1 keep
  refine ⟨?_, ?_⟩
  · intro k
    let c : Cube := (z.1,z.2,k)
    have hretain : ∀ d ∈ h.outerDefects,
        d.configuration c ≠ φ.1 c → d ∈ sosSelectedOuterSubfamily h keep := by
      intro d hd hchange
      let a : HistoryOuterDefect h := ⟨d, hd⟩
      have hcol : historyDefectChangesColumn h z (Sum.inl a) := by
        simp [historyDefectChangesColumn, a]
        exact ⟨k, hchange⟩
      have hkeep := hcarried (Sum.inl a) hcol
      exact Finset.mem_filter.mpr ⟨hd, ⟨hd, hkeep⟩⟩
    change h.intermediate c = sosSelectedIntermediate h keep c
    rw [h.intermediateIsPatch]
    symm
    exact combineAxisDefectSubfamily_eq_of_changesRetained h.outerDefects
      (sosSelectedOuterSubfamily h keep) h.outerSeparated
      (sosSelectedOuterSubfamily_separated h keep) (Finset.filter_subset _ _) c hretain
  · intro k
    let c : Cube := (z.1,z.2,k)
    have hretain : ∀ d : HistoryInnerDefect h,
        d.1.configuration c ≠ h.intermediate c →
          d.1 ∈ sosSelectedInnerSubfamily h keep := by
      intro d hchange
      have hcol : historyDefectChangesColumn h z (Sum.inr d) := by
        simp [historyDefectChangesColumn]
        exact ⟨k, hchange⟩
      have hkeep := hcarried (Sum.inr d) hcol
      exact Finset.mem_filter.mpr ⟨d.2, ⟨d.2, hkeep⟩⟩
    have hkeep : ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
        keep ((historyOverlapGraph h).connectedComponentMk d) := by
      intro d hchange
      exact hcarried d hchange
    change h.finalSurface c = (sosSelectedTwoStepHistory h keep).finalSurface c
    have hselectedFinal : (sosSelectedTwoStepHistory h keep).finalSurface =
        sosSelectedFinal h keep := by
      change combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
        (sosSelectedRebasedInnerFamily h keep)
        (sosSelectedRebasedInnerFamily_separated h keep) = sosSelectedFinal h keep
      exact sosSelectedRebasedInnerFamily_patch_eq h keep
    rw [hselectedFinal]
    exact interfaceComponents_selectedFinal_eq_on_column h keep z hkeep k

/-- The source carrier lemma identifies the enlarged component of every
defect changing a column whose reference face lies in `A`'s pattern. Deleting
all other base components therefore preserves both stage configurations on
that entire column (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_deleteOtherComponents_of_enlargedComponent
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) (z : Square)
    (hq : sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
      sosEnlargedComponentUnion B h A)
    (hc : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0) :
    (∀ k : ℤ,
      h.intermediate (z.1,z.2,k) =
        (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)).intermediate (z.1,z.2,k)) ∧
    (∀ k : ℤ,
      h.finalSurface (z.1,z.2,k) =
        (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)).finalSurface (z.1,z.2,k)) := by
  obtain ⟨C, _, A', hCA', hqA', hall⟩ := sosColumnCarrier_periodic B h z hc
  have hAA' : A' = A := by
    by_contra hne
    have hdis := sosEnlargedComponentUnion_disjoint B h A' A hne
    exact (Set.disjoint_left.mp hdis) hqA' hq
  have hcarried : ∀ d : HistoryDefect h,
      historyDefectChangesColumn h z d →
        (historyOverlapGraph h).connectedComponentMk d ∈ A.supp := by
    intro d hd
    have hdA := (hall d hd).2
    have hD : (sosEnlargedOverlapGraph B h).connectedComponentMk
        ((historyOverlapGraph h).connectedComponentMk d) = A' := by
      simpa [sosReconstructionDefects, sosReconstructionComponent] using hdA
    have hDA : (sosEnlargedOverlapGraph B h).connectedComponentMk
        ((historyOverlapGraph h).connectedComponentMk d) = A := hD.trans hAA'
    exact (A.mem_supp_iff _).mpr hDA
  exact sosColumnCarrier_deleteOtherComponents_of_carried B h A z hcarried

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- The intrinsic enlarged planar union, retaining all base components. -/
def columnCarrierPattern (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) : Set (HexVertex × HexVertex) :=
  ⋃ C ∈ A.supp, h.selectedPattern β C

/-- The original horizontal face belongs to the enlarged planar carrier,
and every defect changing the column is retained in that same group. -/
theorem columnCarrier (h : SosFinitePlanarHistory φ) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (z : Square) (hc : sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0) :
    ∃ C : h.overlapGraph.ConnectedComponent,
      columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
      ∃ A : (h.enlargedGraph β).ConnectedComponent,
        C ∈ A.supp ∧
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ h.columnCarrierPattern β A ∧
        ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp ∧
          ∃ D ∈ A.supp, d ∈ D.supp := by
  obtain ⟨C,⟨hq,hC⟩,_⟩ := h.columnComponent z hc
  let A := (h.enlargedGraph β).connectedComponentMk C
  have hCA : C ∈ A.supp := (A.mem_supp_iff C).mpr rfl
  refine ⟨C,hq,A,hCA,?_,?_⟩
  · apply Set.mem_iUnion₂.mpr
    refine ⟨C,hCA,h.componentTiles_subset_selectedPattern β hR C ?_⟩
    exact Finset.mem_image.mpr ⟨_,(h.componentFootprint_finite C).mem_toFinset.mpr hq,rfl⟩
  · intro d hd
    exact ⟨hC d hd,C,hCA,hC d hd⟩
end SosFinitePlanarHistory

/-- The arbitrary planar component deletion constructor preserves both
physical stage changes on every column carried by that enlarged component.
This is the planar deletion clause at §6.4 [`sec:sos-physical-limit`]. -/
theorem sosColumnCarrier_planarDeleteOtherComponents
    {φ : PlanarFootprintReference} (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∃ hA : SosFinitePlanarHistory φ,
      (∀ k : ℤ, h.intermediate.1 (z.1, z.2, k) = hA.intermediate.1 (z.1, z.2, k)) ∧
      (∀ k : ℤ, h.finalState.1 (z.1, z.2, k) = hA.finalState.1 (z.1, z.2, k)) := by
  exact ⟨h.selectedPlanarHistory β A,
    (h.selectedPlanarHistory_eq_on_column β A z hR hface).1,
    (h.selectedPlanarHistory_eq_on_column β A z hR hface).2⟩

/-- The exact planar and periodic box and displacement conclusions of
`lem:sos-column-component#confinement`, including the period threshold. -/
def SosColumnCarrierConfinementStatement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : Prop :=
    (∀ (φ : PlanarFootprintReference) (P : SosPlanarHistoryPattern)
      (β : ℝ) (hR : 2 ≤ historyRadius β)
      (h : SosFinitePlanarHistory φ) (A : (h.enlargedGraph β).ConnectedComponent)
      (hP : (P.tiles : Set (HexVertex × HexVertex)) =
        h.planarEnlargedComponentPattern β A),
    ∃ hA : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
      (∀ c,
        SosFinitePlanarHistory.faceTile
            (columnReferenceFace φ.spin (c.1, c.2.1)) ∈ P.tiles →
        (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ P.tiles →
        (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
          700 * P.tiles.card)) ∧
    (    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
    ∃ Q : Finset (HexVertex × HexVertex),
      (Q : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q : Set _) ∧
      (honeycomb.induce (triangleSupport Q : Set _)).Connected ∧
      ∃ hA : (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
        let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
        let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
        ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ∀ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
            sosReconstructionPattern B h A = P →
          (∀ z : Square,
            sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
              sosEnlargedComponentUnion B h A →
            ∀ k : ℤ, (h.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k) ∨
              h.finalSurface (z.1,z.2,k) ≠ h.intermediate (z.1,z.2,k)) →
            (QuotientAddGroup.mk (z.1,z.2,k) : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
              (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
                (planarHistory_boxWindow L U : Set Cube)) ∧
          (∀ z : Square,
            sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
              sosEnlargedComponentUnion B h A →
            (|TiltedIsing.columnHeight h.intermediate z -
              TiltedIsing.columnHeight φ.1 z| : ℝ) +
            |TiltedIsing.columnHeight h.finalSurface z -
              TiltedIsing.columnHeight h.intermediate z| ≤
              500 * P.card))

/-- The column displacement bound the proof of Lemma 6.13 [`lem:lower-displacement-tails`], on both
source carriers with the same absolute bound 700 and fixed enlargement one. -/
theorem sosColumnConfinement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    SosColumnCarrierConfinementStatement K hK := by
  obtain ⟨_, hPeriodic⟩ := sosColumnCarrier_confinement K hK
  rcases hPeriodic with ⟨η, hη, hβ⟩
  refine ⟨sosColumnCarrier_planarComponentConfinement, ⟨η, hη, ?_⟩⟩
  intro β
  rcases hβ β with ⟨n₀, hn₀⟩
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hslope B φ hφ P hP hconn hdiam
  rcases hn₀ n Θ₁ Θ₂ hn hslope B φ hφ P hP hconn hdiam with
    ⟨Q, hQφ, hQP, hQinj, hQconn, hQbox⟩
  rcases hQbox with ⟨hA, hbox⟩
  refine ⟨Q, hQφ, hQP, hQinj, hQconn, hA, ?_⟩
  intro L U
  intro hOriginal A hpattern
  let hSelected := sosSelectedTwoStepHistory hOriginal (fun C => C ∈ A.supp)
  have hIncluded := sosColumnCarrier_selectedEnlargedSummandIncluded B hOriginal A
  have hIncludedP : sosEnlargedSummandIncluded B hSelected P := by
    simpa [hSelected, hpattern] using hIncluded
  obtain ⟨hSelectedBox, hSelectedBound⟩ := hbox hSelected hIncludedP
  have hreferenceGraph : IsGraphConfiguration φ.1 :=
    graphConfiguration_of_verticalAntitone φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1
        φ.property.choose_spec 2) hφ.2.2
  have hfinalGraph : IsGraphConfiguration hOriginal.finalSurface := by
    obtain ⟨N, hN⟩ := hOriginal.finalPeriodic
    exact graphConfiguration_of_verticalAntitone hOriginal.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N hOriginal.finalSurface hN 2)
      hOriginal.finalSos
  constructor
  · intro z hq k hchange
    have hc : sosPhysicalDisplacement₁ φ.1 hOriginal.intermediate z ≠ 0 ∨
        sosPhysicalDisplacement₂ hOriginal.intermediate hOriginal.finalSurface z ≠ 0 := by
      rcases hchange with h1 | h2
      · left
        apply (sosPhysicalDisplacement_ne_zero_iff _ _
          hOriginal.intermediateHmsos.1 hreferenceGraph z).2
        exact ⟨k, h1⟩
      · right
        apply (sosPhysicalDisplacement_ne_zero_iff _ _ hfinalGraph
          hOriginal.intermediateHmsos.1 z).2
        exact ⟨k, h2⟩
    obtain ⟨hI, hF⟩ := sosColumnCarrier_deleteOtherComponents_of_enlargedComponent
      B hOriginal A z hq hc
    have hselectedChange : hSelected.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k) ∨
        hSelected.finalSurface (z.1,z.2,k) ≠ hSelected.intermediate (z.1,z.2,k) := by
      rcases hchange with h1 | h2
      · left
        rw [← hI k]
        exact h1
      · right
        rw [← hF k, ← hI k]
        exact h2
    exact hSelectedBox _ hselectedChange
  · intro z hq
    by_cases hzero₁ : sosPhysicalDisplacement₁ φ.1 hOriginal.intermediate z = 0
    · by_cases hzero₂ : sosPhysicalDisplacement₂ hOriginal.intermediate
          hOriginal.finalSurface z = 0
      · have hheight₁ : TiltedIsing.columnHeight hOriginal.intermediate z =
            TiltedIsing.columnHeight φ.1 z := by
          have hh := hzero₁
          unfold sosPhysicalDisplacement₁ at hh
          exact sub_eq_zero.mp hh
        have hheight₂ : TiltedIsing.columnHeight hOriginal.finalSurface z =
            TiltedIsing.columnHeight hOriginal.intermediate z := by
          have hh := hzero₂
          unfold sosPhysicalDisplacement₂ at hh
          exact sub_eq_zero.mp hh
        simpa [hheight₁, hheight₂] using
          (show (0 : ℝ) ≤ 500 * P.card by positivity)
      · have hc : sosPhysicalDisplacement₁ φ.1 hOriginal.intermediate z ≠ 0 ∨
            sosPhysicalDisplacement₂ hOriginal.intermediate hOriginal.finalSurface z ≠ 0 :=
          Or.inr hzero₂
        obtain ⟨hI, hF⟩ := sosColumnCarrier_deleteOtherComponents_of_enlargedComponent
          B hOriginal A z hq hc
        have hheightI : TiltedIsing.columnHeight hOriginal.intermediate z =
            TiltedIsing.columnHeight hSelected.intermediate z := by
          unfold TiltedIsing.columnHeight
          have hs : {k : ℤ | 0 ≤ k ∧ hOriginal.intermediate (z.1,z.2,k) = true} =
              {k : ℤ | 0 ≤ k ∧ hSelected.intermediate (z.1,z.2,k) = true} := by
            ext k
            simp only [Set.mem_setOf_eq, hSelected, ← hI k]
          have hs' : {k : ℤ | k < 0 ∧ hOriginal.intermediate (z.1,z.2,k) = false} =
              {k : ℤ | k < 0 ∧ hSelected.intermediate (z.1,z.2,k) = false} := by
            ext k
            simp only [Set.mem_setOf_eq, hSelected, ← hI k]
          rw [hs, hs']
        have hheightF : TiltedIsing.columnHeight hOriginal.finalSurface z =
            TiltedIsing.columnHeight hSelected.finalSurface z := by
          unfold TiltedIsing.columnHeight
          have hs : {k : ℤ | 0 ≤ k ∧ hOriginal.finalSurface (z.1,z.2,k) = true} =
              {k : ℤ | 0 ≤ k ∧ hSelected.finalSurface (z.1,z.2,k) = true} := by
            ext k
            simp only [Set.mem_setOf_eq, hSelected, ← hF k]
          have hs' : {k : ℤ | k < 0 ∧ hOriginal.finalSurface (z.1,z.2,k) = false} =
              {k : ℤ | k < 0 ∧ hSelected.finalSurface (z.1,z.2,k) = false} := by
            ext k
            simp only [Set.mem_setOf_eq, hSelected, ← hF k]
          rw [hs, hs']
        rw [hheightI, hheightF]
        exact hSelectedBound z
    · have hc : sosPhysicalDisplacement₁ φ.1 hOriginal.intermediate z ≠ 0 ∨
          sosPhysicalDisplacement₂ hOriginal.intermediate hOriginal.finalSurface z ≠ 0 :=
        Or.inl hzero₁
      obtain ⟨hI, hF⟩ := sosColumnCarrier_deleteOtherComponents_of_enlargedComponent
        B hOriginal A z hq hc
      have hheightI : TiltedIsing.columnHeight hOriginal.intermediate z =
          TiltedIsing.columnHeight hSelected.intermediate z := by
        unfold TiltedIsing.columnHeight
        have hs : {k : ℤ | 0 ≤ k ∧ hOriginal.intermediate (z.1,z.2,k) = true} =
            {k : ℤ | 0 ≤ k ∧ hSelected.intermediate (z.1,z.2,k) = true} := by
          ext k
          simp only [Set.mem_setOf_eq, hSelected, ← hI k]
        have hs' : {k : ℤ | k < 0 ∧ hOriginal.intermediate (z.1,z.2,k) = false} =
            {k : ℤ | k < 0 ∧ hSelected.intermediate (z.1,z.2,k) = false} := by
          ext k
          simp only [Set.mem_setOf_eq, hSelected, ← hI k]
        rw [hs, hs']
      have hheightF : TiltedIsing.columnHeight hOriginal.finalSurface z =
          TiltedIsing.columnHeight hSelected.finalSurface z := by
        unfold TiltedIsing.columnHeight
        have hs : {k : ℤ | 0 ≤ k ∧ hOriginal.finalSurface (z.1,z.2,k) = true} =
            {k : ℤ | 0 ≤ k ∧ hSelected.finalSurface (z.1,z.2,k) = true} := by
          ext k
          simp only [Set.mem_setOf_eq, hSelected, ← hF k]
        have hs' : {k : ℤ | k < 0 ∧ hOriginal.finalSurface (z.1,z.2,k) = false} =
            {k : ℤ | k < 0 ∧ hSelected.finalSurface (z.1,z.2,k) = false} := by
          ext k
          simp only [Set.mem_setOf_eq, hSelected, ← hF k]
        rw [hs, hs']
      rw [hheightI, hheightF]
      exact hSelectedBound z

/-- Lemma 3.18 [`lem:sos-column-component`], §6.4 [`sec:sos-physical-limit`]: common carriers and
physical confinement. This helper retains exactly the mixed-envelope
condition as a hypothesis; its geometric conclusions are unconditional. -/
theorem sosColumnCarrier_of_mixedEnvelopes (_hMixed : SosMixedEnvelopesStatement) :
    (∀ {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
      (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square),
      sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0 →
      ∃ C : (historyOverlapGraph h).ConnectedComponent,
        columnReferenceFace φ.1 z ∈ TiltedIsing.Impl.Interface.historyFootprint h C ∧
        ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
          C ∈ A.supp ∧
          sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
            sosEnlargedComponentUnion B h A ∧
          ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
            d ∈ C.supp ∧ d ∈ sosReconstructionDefects B h A) ∧
    (∀ (φ : PlanarFootprintReference) (h : SosFinitePlanarHistory φ)
      (β : ℝ) (hR : 2 ≤ historyRadius β) (z : Square),
      sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0 →
      ∃ C : h.overlapGraph.ConnectedComponent,
        columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
        ∃ A : (h.enlargedGraph β).ConnectedComponent,
          C ∈ A.supp ∧
          SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ h.columnCarrierPattern β A ∧
          ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp ∧
            ∃ D ∈ A.supp, d ∈ D.supp) ∧
    (∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      SosColumnCarrierConfinementStatement K hK) := by
  exact ⟨sosColumnCarrier_periodic,fun φ h β hR z hc => h.columnCarrier β hR z hc,
    sosColumnConfinement⟩

/-- Common carriers and confinement on both actual source history carriers,
§6.4 [`sec:sos-physical-limit`]. The geometric statement needs no mixed-envelope assumption. -/
def SosColumnCarrierStatement : Prop :=
  (∀ {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
      (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square),
      sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0 →
      ∃ C : (historyOverlapGraph h).ConnectedComponent,
        columnReferenceFace φ.1 z ∈ TiltedIsing.Impl.Interface.historyFootprint h C ∧
        ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
          C ∈ A.supp ∧
          sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
            sosEnlargedComponentUnion B h A ∧
          ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
            d ∈ C.supp ∧ d ∈ sosReconstructionDefects B h A) ∧
    (∀ (φ : PlanarFootprintReference) (h : SosFinitePlanarHistory φ)
      (β : ℝ) (hR : 2 ≤ historyRadius β) (z : Square),
      sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0 →
      ∃ C : h.overlapGraph.ConnectedComponent,
        columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
        ∃ A : (h.enlargedGraph β).ConnectedComponent,
          C ∈ A.supp ∧
          SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ h.columnCarrierPattern β A ∧
          ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp ∧
            ∃ D ∈ A.supp, d ∈ D.supp) ∧
    (∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      SosColumnCarrierConfinementStatement K hK)

/-- The unconditional geometric parent Lemma 3.18 [`lem:sos-column-component`]. -/
theorem sosColumnCarrier_node : SosColumnCarrierStatement := by
  exact ⟨sosColumnCarrier_periodic,fun φ h β hR z hc => h.columnCarrier β hR z hc,
    sosColumnConfinement⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Current packet

### `sosColumnCarrier_periodic`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosColumnCarrier_periodic
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hc : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0) :
    ∃ C : (historyOverlapGraph h).ConnectedComponent,
      columnReferenceFace φ.1 z ∈ TiltedIsing.Impl.Interface.historyFootprint h C ∧
      ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
        C ∈ A.supp ∧
        sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
          sosEnlargedComponentUnion B h A ∧
        ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
          d ∈ C.supp ∧ d ∈ sosReconstructionDefects B h A
```

### `SosFinitePlanarHistory.columnCarrier`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem columnCarrier (h : SosFinitePlanarHistory φ) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (z : Square) (hc : sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0) :
    ∃ C : h.overlapGraph.ConnectedComponent,
      columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
      ∃ A : (h.enlargedGraph β).ConnectedComponent,
        C ∈ A.supp ∧
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ h.columnCarrierPattern β A ∧
        ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp ∧
          ∃ D ∈ A.supp, d ∈ D.supp
```

### `sosColumnConfinement`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosColumnConfinement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    SosColumnCarrierConfinementStatement K hK
```

### `sosColumnCarrier_of_mixedEnvelopes`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem sosColumnCarrier_of_mixedEnvelopes (_hMixed : SosMixedEnvelopesStatement) :
    (∀ {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
      (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square),
      sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0 →
      ∃ C : (historyOverlapGraph h).ConnectedComponent,
        columnReferenceFace φ.1 z ∈ TiltedIsing.Impl.Interface.historyFootprint h C ∧
        ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
          C ∈ A.supp ∧
          sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
            sosEnlargedComponentUnion B h A ∧
          ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
            d ∈ C.supp ∧ d ∈ sosReconstructionDefects B h A) ∧
    (∀ (φ : PlanarFootprintReference) (h : SosFinitePlanarHistory φ)
      (β : ℝ) (hR : 2 ≤ historyRadius β) (z : Square),
      sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0 →
      ∃ C : h.overlapGraph.ConnectedComponent,
        columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
        ∃ A : (h.enlargedGraph β).ConnectedComponent,
          C ∈ A.supp ∧
          SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ h.columnCarrierPattern β A ∧
          ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp ∧
            ∃ D ∈ A.supp, d ∈ D.supp) ∧
    (∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      SosColumnCarrierConfinementStatement K hK)
```

Source-clause mapping:

* Source hypotheses: the periodic history is over a monotone reference; the planar history contains the actual two-step separated families. These are the respective native history types.
* Nonzero displacement: the displayed disjunction uses the two physical displacement definitions from §6.4 [`sec:sos-physical-limit`].
* Common base component: `C` contains the column reference face and every changing defect, including changes that cancel between the two steps.
* Common enlarged component: `A` contains `C`; its actual union contains the reference tile; every changing defect belongs to its reconstruction.
* Planar counterpart: the second conjunct uses `SosFinitePlanarHistory` and its actual enlarged graph and carried patterns.
* Confinement constants and quantifiers: the planar clause quantifies over an arbitrary finite history `h` and enlarged component `A`, identifies its enlarged union with `P.tiles`, and bounds the original history on columns carried by that component. The periodic clause quantifies over an arbitrary history `h` and enlarged component `A` and bounds the selected history on its component columns.
* Component deletion: `sosColumnCarrier_deleteOtherComponents_of_enlargedComponent` proves that, on every column carried by `A`, the original history and the history retaining exactly the base components in `A.supp` have identical intermediate and final spins. The proof obtains the carrier of every changing defect from `lem:sos-carried-components`; confinement is applied to the selected history and transferred to the original history by this equality.
* Conditional status: the assembly takes exactly `SosMixedEnvelopesStatement`; its geometric components themselves are unconditional.
-/

/-!
## Unconditional parent

```lean
theorem sosColumnCarrier_node : SosColumnCarrierStatement
```

`SosColumnCarrierStatement` is the full periodic/planar carrier and
confinement conclusion displayed verbatim in the conditional assembly statement
above. No envelope premise is needed for this geometric statement. The
source-clause map in that statement applies unchanged. The conditional wrapper
is retained as a convenience for the requested downstream chain.
-/

/-!
## Confinement node

The public node wrapper is declared verbatim as:

```lean
theorem sosColumnConfinement (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 SosColumnCarrierConfinementStatement K hK
```

The statement alias expands verbatim to the following contract:

```lean
def SosColumnCarrierConfinementStatement (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K): Prop :=
 (∀ (φ : PlanarFootprintReference) (P: SosPlanarHistoryPattern)
 (β : ℝ) (hR: 2 ≤ historyRadius β)
 (h: SosFinitePlanarHistory φ) (A: (h.enlargedGraph β).ConnectedComponent)
 (hP: (P.tiles: Set (HexVertex × HexVertex)) =
 h.planarEnlargedComponentPattern β A),
 ∃ hA: (sosColumnPatternFaces φ P.tiles).Nonempty,
 let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
 let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
 (∀ c,
 SosFinitePlanarHistory.faceTile
 (columnReferenceFace φ.spin (c.1, c.2.1)) ∈ P.tiles →
 (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
 ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
 (∀ z: Square,
 SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ P.tiles →
 (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
 |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
 700 * P.tiles.card)) ∧
 ( ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: Finset (HexVertex × HexVertex),
 (Q: Set _) ⊆ surfacePlaquetteImage φ.1 ∧
 Q.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q: Set _) ∧
 (honeycomb.induce (triangleSupport Q: Set _)).Connected ∧
 ∃ hA: (planarHistory_periodicPatternFaces φ hφ Q).Nonempty,
 let L := planarHistory_faceBoxLower (planarHistory_periodicPatternFaces φ hφ Q) hA
 let U := planarHistory_faceBoxUpper (planarHistory_periodicPatternFaces φ hφ Q) hA
 ∀ h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 ∀ A: (sosEnlargedOverlapGraph B h).ConnectedComponent,
 sosReconstructionPattern B h A = P →
 (∀ z: Square,
 sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
 sosEnlargedComponentUnion B h A →
 ∀ k: ℤ, (h.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k) ∨
 h.finalSurface (z.1,z.2,k) ≠ h.intermediate (z.1,z.2,k)) →
 (QuotientAddGroup.mk (z.1,z.2,k): Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_boxWindow L U: Set Cube)) ∧
 (∀ z: Square,
 sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
 sosEnlargedComponentUnion B h A →
 (|TiltedIsing.columnHeight h.intermediate z -
 TiltedIsing.columnHeight φ.1 z| : ℝ) +
 |TiltedIsing.columnHeight h.finalSurface z -
 TiltedIsing.columnHeight h.intermediate z| ≤
 500 * P.card))
```

Source-clause mapping:

* The planar clause identifies `P.tiles` with `h.planarEnlargedComponentPattern β A`; it does not assume `h.summandIncluded`. Its box and 700 times pattern-card bound apply to the original history on columns carried by `A`.
* The periodic hypotheses retain the compact positive slope set, size threshold, quotient pattern containment, connected support, and flat-diameter bound.
* The component quantifier is `A: (sosEnlargedOverlapGraph B h).ConnectedComponent`; `sosReconstructionPattern B h A = P` identifies its lifted pattern with the quotient pattern under confinement.
* `hSelected` selects exactly the base components in `A.supp`; its enlarged summand inclusion is proved by `sosColumnCarrier_selectedEnlargedSummandIncluded`, with no added premise.
* The A-level deletion equality transfers the box and displacement bounds to the original arbitrary history. Both periodic conclusions are stated for `h` on columns carried by `A`, with displacement at most `500 * P.card`.
* The proof selects `h.selectedPlanarHistory β A`, proves it summand-included for `P.tiles` by `selectedPlanarHistory_summandIncluded`, applies the existing single-summand confinement helper, and transfers the estimates by `selectedPlanarHistory_eq_on_column`.
-/

/-!
## Planar component deletion

```lean
theorem sosColumnCarrier_planarDeleteOtherComponents
    {φ : PlanarFootprintReference} (h : SosFinitePlanarHistory φ)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (A : (h.enlargedGraph β).ConnectedComponent) (z : Square)
    (hface : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈
      h.planarEnlargedComponentPattern β A) :
    ∃ hA : SosFinitePlanarHistory φ,
      (∀ k : ℤ, h.intermediate.1 (z.1, z.2, k) = hA.intermediate.1 (z.1, z.2, k)) ∧
      (∀ k : ℤ, h.finalState.1 (z.1, z.2, k) = hA.finalState.1 (z.1, z.2, k))
```

* `h` is arbitrary finite planar source history; `A` is an arbitrary component
  of its enlarged overlap graph.
* `hA` is the admissible history retaining exactly the outer and inner defects
  whose base components belong to `A`; inner defects are rebased to its
  restricted intermediate state.
* For every height on a column carried by A's enlarged pattern, the original
  and selected intermediate and final states agree. This is the A-level
  deletion equality at §6.4 [`sec:sos-physical-limit`].

The parent
`sosColumnCarrier_node` compiles with the same axiom set.
-/

/-!
## Enlarged-component deletion bridge

```lean
theorem sosColumnCarrier_selectedEnlargedSummandIncluded {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    sosEnlargedSummandIncluded B
      (sosSelectedTwoStepHistory h (fun C => C ∈ A.supp))
      (sosReconstructionPattern B h A)
```

* The arbitrary history and its enlarged component are the source binders.
* `fun C => C ∈ A.supp` is the selection clause of `sosCarriedComponents`.
* The conclusion identifies the selected history's full enlarged summand with the original component pattern.
* The proof constructs the enlarged overlap graph isomorphism after deletion by preserving each base component's footprint, excess, and actual occurrence-piece range.
-/

/-!
## Selected-component graph bridge

### `sosColumnCarrier_selectedBaseComponentEquiv`

```lean
noncomputable def sosColumnCarrier_selectedBaseComponentEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    {C : (historyOverlapGraph h).ConnectedComponent // keep C} ≃
      (historyOverlapGraph (sosSelectedTwoStepHistory h keep)).ConnectedComponent
```

* The left subtype selects exactly the old base components retained by `keep`.
* The right side is the base overlap graph of the selected history.

### `sosColumnCarrier_selectedBaseComponentEquiv_footprint`

```lean
theorem sosColumnCarrier_selectedBaseComponentEquiv_footprint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
    Interface.historyFootprint (sosSelectedTwoStepHistory h keep)
        (sosColumnCarrier_selectedBaseComponentEquiv h keep C) =
      Interface.historyFootprint h C.1
```

* The selected component keeps the entire original physical footprint.

### `sosColumnCarrier_selectedBaseComponentEquiv_mem`

```lean
theorem sosColumnCarrier_selectedBaseComponentEquiv_mem
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (d : HistoryDefect h) (hd : d ∈ C.1.supp) :
    sosGrouping_selectedDefectEquiv h keep
        ⟨d, by
          change keep ((historyOverlapGraph h).connectedComponentMk d)
          rw [(C.1.mem_supp_iff d).mp hd]
          exact C.2⟩ ∈
      (sosColumnCarrier_selectedBaseComponentEquiv h keep C).supp
```

* Every original defect in `C` maps into the corresponding selected base component.

### `sosColumnCarrier_selectedBaseComponentEquiv_mem_back`

```lean
theorem sosColumnCarrier_selectedBaseComponentEquiv_mem_back
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C})
    (d : HistoryDefect (sosSelectedTwoStepHistory h keep))
    (hd : d ∈ (sosColumnCarrier_selectedBaseComponentEquiv h keep C).supp) :
    ((sosGrouping_selectedDefectEquiv h keep).symm d).1 ∈ C.1.supp
```

* Every selected defect in that component has its source defect in `C`.

-/
