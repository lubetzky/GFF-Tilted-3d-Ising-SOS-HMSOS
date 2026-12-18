-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryCarriers
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletionIdentity
public import TiltedIsing.Impl.Interface.InterfaceComponentsInsertion
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeEquiv

/-! # The interface history and component-collection carriers

The component decomposition for `F^I_t(W)` in the proof of Proposition 3.25 [`prop:interface-positive-budget`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A lifted two-square neighborhood depends only on the corresponding transverse quotient point.
-/
theorem interfaceBudgetAxisSupportLift_nbhd2_orbitInvariant (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (x y : Square)
    (hxy : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk y) :
    x ∈ nbhd2 (axisSupportLift i D) ↔ y ∈ nbhd2 (axisSupportLift i D) := by
  have himp (x y : Square)
      (hxy : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk y) :
      x ∈ nbhd2 (axisSupportLift i D) → y ∈ nbhd2 (axisSupportLift i D) := by
    intro hx
    obtain ⟨a, ha, hdist⟩ := mem_nbhd2_exists hx
    have hperiod : x - y ∈ (axisPeriodMap n Θ₁ Θ₂ i).range :=
      QuotientAddGroup.eq_iff_sub_mem.mp hxy
    obtain ⟨p, hp⟩ := hperiod
    have hxy' : x = y + axisPeriodMap n Θ₁ Θ₂ i p := by
      rw [hp]
      abel
    have ha' : a - axisPeriodMap n Θ₁ Θ₂ i p ∈ axisSupportLift i D := by
      change (QuotientAddGroup.mk (a - axisPeriodMap n Θ₁ Θ₂ i p) :
        AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
      have hquot : (QuotientAddGroup.mk (a - axisPeriodMap n Θ₁ Θ₂ i p) :
          AxisSquareTorus n Θ₁ Θ₂ i) = QuotientAddGroup.mk a := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        refine ⟨-p, ?_⟩
        simp [map_neg, sub_eq_add_neg, add_assoc]
      rw [hquot]
      exact ha
    have hdist' : sqStarDist y (a - axisPeriodMap n Θ₁ Θ₂ i p) ≤ 2 := by
      rw [sqStarDist_eq_supDist] at hdist ⊢
      have hfst : y.1 - (a - axisPeriodMap n Θ₁ Θ₂ i p).1 = x.1 - a.1 := by
        rw [hxy']
        simp [sub_eq_add_neg]
        ring
      have hsnd : y.2 - (a - axisPeriodMap n Θ₁ Θ₂ i p).2 = x.2 - a.2 := by
        rw [hxy']
        simp [sub_eq_add_neg]
        ring
      rw [hfst, hsnd]
      exact hdist
    exact mem_nbhd2_of_sqStarDist_le ha' hdist'
  exact ⟨himp x y hxy, himp y x hxy.symm⟩

/-- An assigned physical reference footprint depends only on each face's orbit. -/
theorem interfaceBudgetAxisReferenceFootprint_orbitInvariant (i : Fin 3)
    (σ : Cube → Bool) (M : ℕ) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (q r : OrientedReferenceFace)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ axisReferenceFootprint i σ (nbhd2 (axisSupportLift i D)) ↔
      r ∈ axisReferenceFootprint i σ (nbhd2 (axisSupportLift i D)) := by
  have hdir : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hface : q ∈ orientedReferenceFaces σ ↔ r ∈ orientedReferenceFaces σ :=
    orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ M σ hσ q r horbit
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hbase
  have htransverse :
      (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i r.1.1) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    obtain ⟨a, b, hp⟩ := (mem_physicalLattice n Θ₁ Θ₂ _).mp hperiod
    refine ⟨(a, b), ?_⟩
    change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ (a, b)) =
      axisPlanePoint i q.1.1 - axisPlanePoint i r.1.1
    have hprojection := congrArg (axisPlanePoint i) hp
    have hsub : axisPlanePoint i (q.1.1 - r.1.1) =
        axisPlanePoint i q.1.1 - axisPlanePoint i r.1.1 := by
      simpa [axisProjection, axisPlanePoint] using
        (axisProjection i).map_sub q.1.1 r.1.1
    simpa [physicalPeriods] using hprojection.symm.trans hsub
  have htransverse' :
      (QuotientAddGroup.mk (axisPlanePoint i
          (q.1.1 + TiltedIsing.unitVec q.1.2)) : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i
          (r.1.1 + TiltedIsing.unitVec r.1.2)) := by
    rw [hdir]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    obtain ⟨a, b, hp⟩ := (mem_physicalLattice n Θ₁ Θ₂ _).mp hperiod
    refine ⟨(a, b), ?_⟩
    change axisPlanePoint i (physicalPeriods n Θ₁ Θ₂ (a, b)) =
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec r.1.2) -
        axisPlanePoint i (r.1.1 + TiltedIsing.unitVec r.1.2)
    have hdiff : (q.1.1 + TiltedIsing.unitVec r.1.2) -
        (r.1.1 + TiltedIsing.unitVec r.1.2) = q.1.1 - r.1.1 := by
      abel
    have hprojection := congrArg (axisPlanePoint i) hp
    have hsub : axisPlanePoint i
        ((q.1.1 + TiltedIsing.unitVec r.1.2) -
          (r.1.1 + TiltedIsing.unitVec r.1.2)) =
        axisPlanePoint i (q.1.1 + TiltedIsing.unitVec r.1.2) -
          axisPlanePoint i (r.1.1 + TiltedIsing.unitVec r.1.2) := by
      simpa [axisProjection, axisPlanePoint] using
        (axisProjection i).map_sub
          (q.1.1 + TiltedIsing.unitVec r.1.2)
          (r.1.1 + TiltedIsing.unitVec r.1.2)
    have hreplace := congrArg (axisPlanePoint i) hdiff.symm
    simpa [physicalPeriods] using hprojection.symm.trans (hreplace.trans hsub)
  constructor
  · rintro ⟨hqface, hq0, hq1⟩
    exact ⟨hface.mp hqface,
      (interfaceBudgetAxisSupportLift_nbhd2_orbitInvariant i D _ _ htransverse).mp hq0,
      (interfaceBudgetAxisSupportLift_nbhd2_orbitInvariant i D _ _ htransverse').mp hq1⟩
  · rintro ⟨hrface, hr0, hr1⟩
    exact ⟨hface.mpr hrface,
      (interfaceBudgetAxisSupportLift_nbhd2_orbitInvariant i D _ _ htransverse).mpr hr0,
      (interfaceBudgetAxisSupportLift_nbhd2_orbitInvariant i D _ _ htransverse').mpr hr1⟩

/-- The finite set of connected components of the base overlap graph of a complete history.
The graph vertices are the finite lower-component and third-stage-state carriers
(§3.3.3 [`sec:interface-components`]). -/
noncomputable def interfaceBudgetBaseComponents
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent := by
  classical
  letI : Fintype (InterfaceBaseObject X.lower X.verticalDefects) := Fintype.ofFinite _
  letI : Fintype (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent :=
    Fintype.ofFinite _
  exact Finset.univ

/-- The canonical complete history obtained by deleting every base component except `C`.
This retains the actual recomputed lower reference, rebased vertical states, and interface patch
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceBudgetIsolatedHistory
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ :=
  Classical.choose (interfaceComponents_independentDeletion_innerData X (fun D => D = C))

/-- A proposed group is exactly one connected base component when all of the history's base
objects lie in its selected component. -/
theorem interfaceBudgetGroup_baseGraph_connected
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    (interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects).Connected := by
  classical
  let K := interfaceBaseOverlapGraph G.history.lower G.history.verticalDefects
  letI : Nonempty (InterfaceBaseObject G.history.lower G.history.verticalDefects) :=
    ⟨Classical.choose G.component.exists_rep⟩
  refine ⟨?_⟩
  intro a b
  let f : G.component.toSimpleGraph →g K := {
    toFun := fun x => x.1
    map_rel' := by
      intro x y hxy
      exact hxy
  }
  exact (G.component.connected_toSimpleGraph.preconnected
    ⟨a, G.everyMemberBelongs a⟩ ⟨b, G.everyMemberBelongs b⟩).map f

/-- The selected component's assigned footprint is the union footprint of its one-component
history (§3.3.3 [`sec:interface-components`]). -/
theorem interfaceBudgetGroup_footprint_eq_component
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceProposedGroupFootprint G =
      (interfaceBaseFootprintComponents G.history.lower G.history.verticalDefects
        G.component).1 := rfl

theorem interfaceBudgetTwoStepHistory_ext
    (H K : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuter : H.outerDefects = K.outerDefects)
    (hIntermediate : H.intermediate = K.intermediate)
    (hInner : HEq H.innerDefects K.innerDefects)
    (hFinal : H.finalSurface = K.finalSurface) : H = K := by
  cases H with
  | mk outerDefects _ _ intermediate _ _ _ _ innerDefects _ _ finalSurface _ _ _ _ =>
    cases K with
    | mk outerDefects' _ _ intermediate' _ _ _ _ innerDefects' _ _ finalSurface' _ _ _ _ =>
      cases hOuter
      cases hIntermediate
      cases hInner
      cases hFinal
      rfl

theorem interfaceBudgetFinsetMapCast_heq
    {β : Sort*} {α : β → Type*} {x y : β} (h : x = y)
    (s : Finset (α x)) : HEq s (s.map (Equiv.cast (congrArg α h)).toEmbedding) := by
  cases h
  simp

private theorem interfaceBudgetAxisDefectCast_support
    {H K : Cube → Bool} (hHK : H = K)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 H) :
    (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hHK) d).support = d.support := by
  cases hHK
  rfl

private theorem interfaceBudgetAxisDefectCast_configuration
    {H K : Cube → Bool} (hHK : H = K)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 H) :
    (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hHK) d).configuration =
      d.configuration := by
  cases hHK
  rfl

private theorem interfaceBudgetAxisTwoDefectCast_configuration
    {H K : Cube → Bool} (hHK : H = K)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 H) :
    (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hHK) d).configuration =
      d.configuration := by
  cases hHK
  rfl

/-- The base overlap graphs of histories with the same lower data and dependent vertical family
are isomorphic by their assigned-footprint identities. -/
def interfaceBudgetBaseOverlapGraphIsoOfData
    {H K : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 H.finalSurface)}
    {G : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 K.finalSurface)}
    (hHistory : H = K) (hFamily : HEq F G) :
    interfaceBaseOverlapGraph H F ≃g interfaceBaseOverlapGraph K G := by
  let e : InterfaceBaseObject H F ≃ InterfaceBaseObject K G := by
    cases hHistory
    cases hFamily
    exact Equiv.refl _
  have hfoot (d : InterfaceBaseObject H F) :
      interfaceBaseAssignedFootprint H F d =
        interfaceBaseAssignedFootprint K G (e d) := by
    cases hHistory
    cases hFamily
    rfl
  exact interfaceBaseOverlapGraphIsoOfFootprintEquiv H F K G e hfoot

theorem interfaceBudgetBaseOverlapGraphIsoOfData_assignedFootprint
    {H K : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 H.finalSurface)}
    {G : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 K.finalSurface)}
    (hHistory : H = K) (hFamily : HEq F G)
    (d : InterfaceBaseObject H F) :
    interfaceBaseAssignedFootprint H F d =
      interfaceBaseAssignedFootprint K G
        ((interfaceBudgetBaseOverlapGraphIsoOfData hHistory hFamily).toEquiv d) := by
  unfold interfaceBudgetBaseOverlapGraphIsoOfData
  dsimp only
  cases hHistory
  cases hFamily
  rfl

/-- The one-component history obtained by deletion, packaged as a proposed group. Its retained
overlap graph is connected because deletion identifies it with the original component's induced
graph (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceBudgetIsolatedGroup
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let Y := interfaceBudgetIsolatedHistory X C
  let K := sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keep)
  have hOuter : Y.lower.outerDefects = K.outerDefects := by
    calc
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep := hdata.1
      _ = sosSelectedOuterSubfamily X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_retainedOuter_eq_sosSelected X keep
      _ = K.outerDefects := rfl
  have hIntermediate : Y.lower.intermediate = K.intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep :=
        hdata.2.1
      _ = sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X keep
      _ = K.intermediate := rfl
  have hInner : HEq Y.lower.innerDefects K.innerDefects := by
    change HEq Y.lower.innerDefects
      (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep))
    exact hdata.2.2.1
  have hFinal : Y.lower.finalSurface = K.finalSurface := by
    calc
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
        hdata.2.2.2.1
      _ = K.finalSurface := interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep
  have hLower : Y.lower = K :=
    interfaceBudgetTwoStepHistory_ext Y.lower K hOuter hIntermediate hInner hFinal
  have hVertical : HEq Y.verticalDefects
      (interfaceComponents_selectedVerticalFamily X keep) := by
    have hY : HEq Y.verticalDefects
        (interfaceComponents_rebasedRetainedVerticalFamily X keep) := hdata.2.2.2.2.1
    have hCast : HEq (interfaceComponents_rebasedRetainedVerticalFamily X keep)
        (interfaceComponents_selectedVerticalFamily X keep) := by
      unfold interfaceComponents_selectedVerticalFamily
      rw [interfaceComponents_rebasedRetainedVerticalFamilySelected]
      exact interfaceBudgetFinsetMapCast_heq
        (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
        (interfaceComponents_rebasedRetainedVerticalFamily X keep)
    exact hY.trans hCast
  let eGraph := interfaceBudgetBaseOverlapGraphIsoOfData hLower hVertical
  have hConnectedK := interfaceComponents_singleComponentDeletion_graphConnected X C
  have hConnectedY :
      (interfaceBaseOverlapGraph Y.lower Y.verticalDefects).Connected :=
    eGraph.connected_iff.mpr hConnectedK
  let d := Classical.choose C.exists_rep
  have hd : d ∈ C.supp := Classical.choose_spec C.exists_rep
  have hdKeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d) := by
    change (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d = C
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hd
  let rootK := interfaceComponents_restrictedBaseObjectEquivSelected X keep ⟨d, hdKeep⟩
  let rootY := eGraph.toEquiv.symm rootK
  refine ⟨Y, (interfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk rootY, ?_⟩
  intro a
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff
    ((interfaceBaseOverlapGraph Y.lower Y.verticalDefects).connectedComponentMk rootY) a).mpr
  exact (SimpleGraph.ConnectedComponent.sound (hConnectedY rootY a)).symm

/-- Deleting a single base component has the exact allocated energy of that component.
This is the component energy identity used in the positive collection weight. -/
theorem interfaceBudgetIsolatedHistory_energy
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBudgetIsolatedHistory X C).excess =
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  classical
  let Y := interfaceBudgetIsolatedHistory X C
  have hfields := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
  have hY := interfaceIsolatedComponent_excess X C
  have hinterface : Y.interface = interfaceRestrictedInterface X (fun D => D = C) := hfields.2.2.2.2.2.1
  rw [CompleteInterfaceHistory.excess, hinterface]
  exact hY

/-- An inner lower defect retained by deletion occurs in the isolated history with its support
and values unchanged on that support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedHistory_innerDefect_of_source
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryInnerDefect X.lower) :
    ∃ e : HistoryInnerDefect
        (interfaceBudgetIsolatedHistory X
          ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
            (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d))))).lower,
      e.val.support = d.val.support ∧
      ∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
        e.val.configuration c = d.val.configuration c := by
  classical
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d)))
  let keep' := interfaceComponents_keepLower X (fun D => D = C)
  have hdKeep : keep' ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d)) := by
    change (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d))) = C
    rfl
  have hkeepEq : keep' ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d)) := hdKeep
  let g : SosSelectedInnerIndex X.lower keep' := ⟨d, hkeepEq⟩
  let e := sosSelectedInnerRebaseIndex X.lower keep' g
  have heMember : e ∈ sosSelectedRebasedInnerFamily X.lower keep' :=
    Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
  let Y := interfaceBudgetIsolatedHistory X C
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
  have hmid : Y.lower.intermediate =
      (sosSelectedTwoStepHistory X.lower keep').intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects
          (fun D => D = C) := hdata.2.1
      _ = sosSelectedIntermediate X.lower keep' :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X (fun D => D = C)
      _ = (sosSelectedTwoStepHistory X.lower keep').intermediate := rfl
  have hfamily : HEq Y.lower.innerDefects
      (sosSelectedTwoStepHistory X.lower keep').innerDefects := by
    change HEq Y.lower.innerDefects
      (sosSelectedRebasedInnerFamily X.lower keep')
    exact hdata.2.2.1
  let hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hmid.symm
  let eY := Equiv.cast hCast e
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hmid.symm
    (sosSelectedRebasedInnerFamily X.lower keep')
  have hfamilyCast : HEq Y.lower.innerDefects
      ((sosSelectedRebasedInnerFamily X.lower keep').map (Equiv.cast hCast).toEmbedding) :=
    hfamily.trans hcastFamily
  have hfamilyEq : Y.lower.innerDefects =
      (sosSelectedRebasedInnerFamily X.lower keep').map (Equiv.cast hCast).toEmbedding :=
    eq_of_heq hfamilyCast
  have heY : eY ∈ Y.lower.innerDefects := by
    rw [hfamilyEq]
    exact Finset.mem_map.mpr ⟨e, heMember, rfl⟩
  refine ⟨⟨eY, heY⟩, ?_, ?_⟩
  · change eY.support = d.val.support
    rw [interfaceBudgetAxisDefectCast_support hmid.symm e]
    exact sosSelectedInnerRebaseIndex_support X.lower keep' g
  · intro c hc
    change eY.configuration c = d.val.configuration c
    rw [interfaceBudgetAxisDefectCast_configuration hmid.symm e]
    exact sosSelectedInnerRebaseIndex_eq_on_support X.lower keep' g c hc

/-- Inner lower defects in a deleted component correspond exactly to retained source defects,
with supports and on support states preserved (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedHistory_innerDefect_to_source
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (e : HistoryInnerDefect (interfaceBudgetIsolatedHistory X C).lower) :
    ∃ d : HistoryInnerDefect X.lower,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d))) = C ∧
      e.val.support = d.val.support ∧
      ∀ c : Cube, axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
        e.val.configuration c = d.val.configuration c := by
  classical
  let keep' := interfaceComponents_keepLower X (fun D => D = C)
  let Y := interfaceBudgetIsolatedHistory X C
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
  have hmid : Y.lower.intermediate =
      (sosSelectedTwoStepHistory X.lower keep').intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects
          (fun D => D = C) := hdata.2.1
      _ = sosSelectedIntermediate X.lower keep' :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X (fun D => D = C)
      _ = (sosSelectedTwoStepHistory X.lower keep').intermediate := rfl
  have hfamily : HEq Y.lower.innerDefects
      (sosSelectedTwoStepHistory X.lower keep').innerDefects := by
    change HEq Y.lower.innerDefects
      (sosSelectedRebasedInnerFamily X.lower keep')
    exact hdata.2.2.1
  let hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 1) hmid.symm
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hmid.symm
    (sosSelectedRebasedInnerFamily X.lower keep')
  have hfamilyCast : HEq Y.lower.innerDefects
      ((sosSelectedRebasedInnerFamily X.lower keep').map (Equiv.cast hCast).toEmbedding) :=
    hfamily.trans hcastFamily
  have hfamilyEq : Y.lower.innerDefects =
      (sosSelectedRebasedInnerFamily X.lower keep').map (Equiv.cast hCast).toEmbedding :=
    eq_of_heq hfamilyCast
  let eY : HistoryInnerDefect Y.lower := ⟨e.val, e.property⟩
  have heval : eY.val ∈ Y.lower.innerDefects := eY.property
  have heMap : eY.val ∈
      (sosSelectedRebasedInnerFamily X.lower keep').map (Equiv.cast hCast).toEmbedding :=
    hfamilyEq ▸ heval
  rcases Finset.mem_map.mp heMap with ⟨f, hf, hfe⟩
  rcases Finset.mem_image.mp hf with ⟨g, -, hfg⟩
  let d : HistoryInnerDefect X.lower := g.1
  have hcomponent :
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d))) = C := g.2
  have hsCast := interfaceBudgetAxisDefectCast_support hmid.symm f
  have hsfg : f.support = d.val.support := by
    rw [← hfg]
    exact sosSelectedInnerRebaseIndex_support X.lower keep' g
  have hse : eY.val.support = (Equiv.cast hCast f).support :=
    (congrArg (fun x : AxisTorusDefect n Θ₁ Θ₂ 1 Y.lower.intermediate => x.support) hfe).symm
  refine ⟨d, hcomponent, ?_, ?_⟩
  · calc
      eY.val.support = (Equiv.cast hCast f).support := hse
      _ = f.support := hsCast
      _ = d.val.support := hsfg
  · intro c hc
    have hconfigCast := interfaceBudgetAxisDefectCast_configuration hmid.symm f
    have hcfgEF : eY.val.configuration = (Equiv.cast hCast f).configuration :=
      (congrArg (fun x : AxisTorusDefect n Θ₁ Θ₂ 1 Y.lower.intermediate => x.configuration) hfe).symm
    calc
      eY.val.configuration c = (Equiv.cast hCast f).configuration c := congrFun hcfgEF c
      _ = f.configuration c := by rw [hconfigCast]
      _ = (sosSelectedInnerRebaseIndex X.lower keep' g).configuration c := by rw [← hfg]
      _ = d.val.configuration c :=
        sosSelectedInnerRebaseIndex_eq_on_support X.lower keep' g c hc

/-- A third-stage state retained by deletion occurs in the isolated history with its support
and on support values unchanged (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedHistory_verticalDefect_of_source
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (d : ↥X.verticalDefects) :
    ∃ e : ↥(interfaceBudgetIsolatedHistory X
        ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (Sum.inr d))).verticalDefects,
      e.1.support = d.1.support ∧
      ∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support →
        e.1.configuration c = d.1.configuration c := by
  classical
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inr d)
  let keep' := fun D => D = C
  let r : ↥(interfaceRetainedVerticalDefects X keep') := by
    refine ⟨d.1, Finset.mem_filter.mpr ⟨d.2, ?_⟩⟩
    exact ⟨d.2, rfl⟩
  let q := interfaceComponents_rebasedRetainedVerticalDefect X keep' r
  have hqMember : q ∈ interfaceComponents_rebasedRetainedVerticalFamily X keep' := by
    change q ∈ (interfaceRetainedVerticalDefects X keep').attach.image
      (interfaceComponents_rebasedRetainedVerticalDefect X keep')
    exact Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
  let Y := interfaceBudgetIsolatedHistory X C
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keep')
  have hfinal : Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep' :=
    hdata.2.2.2.1
  have hvertical : HEq Y.verticalDefects
      (interfaceComponents_rebasedRetainedVerticalFamily X keep') := hdata.2.2.2.2.1
  let hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hfinal.symm
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hfinal.symm
    (interfaceComponents_rebasedRetainedVerticalFamily X keep')
  have hfamilyCast : HEq Y.verticalDefects
      ((interfaceComponents_rebasedRetainedVerticalFamily X keep').map
        (Equiv.cast hCast).toEmbedding) := hvertical.trans hcastFamily
  have hfamilyEq : Y.verticalDefects =
      (interfaceComponents_rebasedRetainedVerticalFamily X keep').map
        (Equiv.cast hCast).toEmbedding := eq_of_heq hfamilyCast
  let qY := Equiv.cast hCast q
  have hqY : qY ∈ Y.verticalDefects := by
    rw [hfamilyEq]
    exact Finset.mem_map.mpr ⟨q, hqMember, rfl⟩
  refine ⟨⟨qY, hqY⟩, ?_, ?_⟩
  · change qY.support = d.1.support
    rw [interfaceAxisDefectCast_supportConfiguration hfinal.symm q]
    exact interfaceComponents_rebasedRetainedVerticalDefect_support X keep' r
  · intro c hc
    change qY.configuration c = d.1.configuration c
    rw [interfaceBudgetAxisTwoDefectCast_configuration hfinal.symm q]
    have hcR : axisPlanePoint 2 c ∈ axisSupportLift 2 r.1.support := by
      have hrSupport : r.1.support = d.1.support := rfl
      rw [hrSupport]
      exact hc
    exact interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support X keep' r c hcR

/-- Every third-stage state in an isolated component is the support-preserving rebase of an
original third-stage state in that component (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedHistory_verticalDefect_to_source
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (e : ↥(interfaceBudgetIsolatedHistory X C).verticalDefects) :
    ∃ d : ↥X.verticalDefects,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr d) = C ∧
      e.1.support = d.1.support ∧
      ∀ c : Cube, axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support →
        e.1.configuration c = d.1.configuration c := by
  classical
  let keep' := fun D => D = C
  let Y := interfaceBudgetIsolatedHistory X C
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keep')
  have hfinal : Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep' :=
    hdata.2.2.2.1
  have hvertical : HEq Y.verticalDefects
      (interfaceComponents_rebasedRetainedVerticalFamily X keep') := hdata.2.2.2.2.1
  let hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hfinal.symm
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hfinal.symm
    (interfaceComponents_rebasedRetainedVerticalFamily X keep')
  have hfamilyCast : HEq Y.verticalDefects
      ((interfaceComponents_rebasedRetainedVerticalFamily X keep').map
        (Equiv.cast hCast).toEmbedding) := hvertical.trans hcastFamily
  have hfamilyEq : Y.verticalDefects =
      (interfaceComponents_rebasedRetainedVerticalFamily X keep').map
        (Equiv.cast hCast).toEmbedding := eq_of_heq hfamilyCast
  let eY : ↥Y.verticalDefects := ⟨e.1, e.2⟩
  have heval : eY.1 ∈ Y.verticalDefects := eY.2
  have heMap : eY.1 ∈
      (interfaceComponents_rebasedRetainedVerticalFamily X keep').map
        (Equiv.cast hCast).toEmbedding := hfamilyEq ▸ heval
  rcases Finset.mem_map.mp heMap with ⟨q, hq, hqe⟩
  change q ∈ (interfaceRetainedVerticalDefects X keep').attach.image
      (interfaceComponents_rebasedRetainedVerticalDefect X keep') at hq
  rcases Finset.mem_image.mp hq with ⟨r, hr, hqr⟩
  have hrmem := Finset.mem_filter.mp r.2
  let d : ↥X.verticalDefects := ⟨r.1, hrmem.1⟩
  rcases hrmem.2 with ⟨hd, hkeep⟩
  have hcomponent :
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr d) = C := by
    have heq : (⟨r.1, hd⟩ : ↥X.verticalDefects) = d := Subtype.ext rfl
    change (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d) = C
    rw [← heq]
    exact hkeep
  have hqCast := interfaceAxisDefectCast_supportConfiguration hfinal.symm q
  have hqrSupport : q.support = d.1.support := by
    calc
      q.support = (interfaceComponents_rebasedRetainedVerticalDefect X keep' r).support :=
        congrArg AxisTorusDefect.support hqr.symm
      _ = r.1.support := interfaceComponents_rebasedRetainedVerticalDefect_support X keep' r
      _ = d.1.support := rfl
  have heSupport : eY.1.support = (Equiv.cast hCast q).support := by
    exact (congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 2 Y.lower.finalSurface => z.support) hqe).symm
  refine ⟨d, hcomponent, ?_, ?_⟩
  · calc
      eY.1.support = (Equiv.cast hCast q).support := heSupport
      _ = q.support := hqCast
      _ = d.1.support := hqrSupport
  · intro c hc
    have heConfig : eY.1.configuration = (Equiv.cast hCast q).configuration := by
      exact (congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 2 Y.lower.finalSurface => z.configuration) hqe).symm
    have hcR : axisPlanePoint 2 c ∈ axisSupportLift 2 r.1.support := by
      have hrSupport : r.1.support = d.1.support := rfl
      rw [hrSupport]
      exact hc
    have hqConfig : q.configuration c = d.1.configuration c := by
      calc
        q.configuration c =
            (interfaceComponents_rebasedRetainedVerticalDefect X keep' r).configuration c :=
          congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 2
            (interfaceRestrictedOutput X.lower X.verticalDefects keep') => z.configuration c)
              hqr.symm
        _ = r.1.configuration c :=
          interfaceComponents_rebasedRetainedVerticalDefect_eq_on_support X keep' r c hcR
        _ = d.1.configuration c := rfl
    calc
      eY.1.configuration c = (Equiv.cast hCast q).configuration c := congrFun heConfig c
      _ = q.configuration c := by rw [interfaceBudgetAxisTwoDefectCast_configuration hfinal.symm q]
      _ = d.1.configuration c := hqConfig

/-- The assigned footprint of an isolated deleted group is exactly the original base component's
union footprint. The equality is the footprint-preserving deletion graph isomorphism
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetIsolatedGroup_footprint_eq_component
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup X C) =
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let Y := interfaceBudgetIsolatedHistory X C
  let K := sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X keep)
  have hOuter : Y.lower.outerDefects = K.outerDefects := by
    calc
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep := hdata.1
      _ = sosSelectedOuterSubfamily X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_retainedOuter_eq_sosSelected X keep
      _ = K.outerDefects := rfl
  have hIntermediate : Y.lower.intermediate = K.intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep :=
        hdata.2.1
      _ = sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X keep
      _ = K.intermediate := rfl
  have hInner : HEq Y.lower.innerDefects K.innerDefects := by
    change HEq Y.lower.innerDefects
      (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep))
    exact hdata.2.2.1
  have hFinal : Y.lower.finalSurface = K.finalSurface := by
    calc
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
        hdata.2.2.2.1
      _ = K.finalSurface := interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep
  have hLower : Y.lower = K :=
    interfaceBudgetTwoStepHistory_ext Y.lower K hOuter hIntermediate hInner hFinal
  have hVertical : HEq Y.verticalDefects
      (interfaceComponents_selectedVerticalFamily X keep) := by
    have hY : HEq Y.verticalDefects
        (interfaceComponents_rebasedRetainedVerticalFamily X keep) := hdata.2.2.2.2.1
    have hCast : HEq (interfaceComponents_rebasedRetainedVerticalFamily X keep)
        (interfaceComponents_selectedVerticalFamily X keep) := by
      unfold interfaceComponents_selectedVerticalFamily
      rw [interfaceComponents_rebasedRetainedVerticalFamilySelected]
      exact interfaceBudgetFinsetMapCast_heq
        (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
        (interfaceComponents_rebasedRetainedVerticalFamily X keep)
    exact hY.trans hCast
  let eGraph := interfaceBudgetBaseOverlapGraphIsoOfData hLower hVertical
  let eOld := interfaceComponents_restrictedBaseObjectEquivSelected X keep
  let e : InterfaceBaseObject Y.lower Y.verticalDefects ≃
      {d : InterfaceBaseObject X.lower X.verticalDefects //
        keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)} :=
    eGraph.toEquiv.trans eOld.symm
  have hfoot (d : InterfaceBaseObject Y.lower Y.verticalDefects) :
      interfaceBaseAssignedFootprint Y.lower Y.verticalDefects d =
        interfaceBaseAssignedFootprint X.lower X.verticalDefects (e d).1 := by
    have h1 := interfaceBudgetBaseOverlapGraphIsoOfData_assignedFootprint
      hLower hVertical d
    have h2 := interfaceComponents_restrictedBaseObjectEquivSelected_footprint
      X keep (e d)
    have he : eOld (e d) = eGraph.toEquiv d := by
      simp [e]
    rw [he] at h2
    exact h1.trans h2.symm
  let G := interfaceBudgetIsolatedGroup X C
  have hGroupUnion : interfaceProposedGroupFootprint G =
      ⋃ d : InterfaceBaseObject Y.lower Y.verticalDefects,
        interfaceBaseAssignedFootprint Y.lower Y.verticalDefects d := by
    ext q
    constructor
    · intro hq
      rcases Set.mem_iUnion₂.mp hq with ⟨d, _, hdq⟩
      exact Set.mem_iUnion.mpr ⟨d, hdq⟩
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨d, hdq⟩
      exact Set.mem_iUnion₂.mpr ⟨d, G.everyMemberBelongs d, hdq⟩
  rw [hGroupUnion]
  ext q
  constructor
  · intro hq
    rcases Set.mem_iUnion.mp hq with ⟨d, hdq⟩
    let dX := e d
    have hkeep : dX.1 ∈ C.supp := by
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff C dX.1).mpr
      exact dX.2
    have hassigned := hfoot d
    rw [hassigned] at hdq
    exact Set.mem_iUnion₂.mpr ⟨dX.1, hkeep, hdq⟩
  · intro hq
    rcases Set.mem_iUnion₂.mp hq with ⟨d, hdC, hdq⟩
    have hkeep : keep
        ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d) :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hdC
    let dY := e.symm ⟨d, hkeep⟩
    have hassigned := hfoot dY
    have hval : (e dY).1 = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hkeep⟩)
    have hdqY : q ∈ interfaceBaseAssignedFootprint Y.lower Y.verticalDefects dY := by
      rw [hassigned, hval]
      exact hdq
    exact Set.mem_iUnion.mpr ⟨dY, hdqY⟩

/-- The finite family of all one-component histories obtained by deleting every other base
component (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceBudgetDecomposeGroups
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) := by
  classical
  exact (interfaceBudgetBaseComponents X).image (interfaceBudgetIsolatedGroup X)

/-- The lower outer states retained by all isolated base components partition the original outer
family. -/
theorem interfaceBudgetDecomposeGroups_outer_union
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (interfaceBudgetDecomposeGroups X).biUnion
      (fun G => G.history.lower.outerDefects) = X.lower.outerDefects := by
  classical
  ext d
  constructor
  · intro hd
    rcases Finset.mem_biUnion.mp hd with ⟨G, hG, hdG⟩
    rcases Finset.mem_image.mp hG with ⟨C, hC, rfl⟩
    have hfields := Classical.choose_spec
      (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
    have hOuter := hfields.1
    change (interfaceBudgetIsolatedGroup X C).history.lower.outerDefects =
      interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C) at hOuter
    rw [hOuter] at hdG
    exact (Finset.mem_filter.mp hdG).1
  · intro hd
    let a : HistoryOuterDefect X.lower := ⟨d, hd⟩
    let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inl a)))
    have hkeep : (fun D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent =>
        D = C)
        ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl a))) := by
      rfl
    have hretained : d ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects
        (fun D => D = C) := by
      apply Finset.mem_filter.mpr
      exact ⟨hd, ⟨hd, hkeep⟩⟩
    have hfields := Classical.choose_spec
      (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
    have hOuter := hfields.1
    change (interfaceBudgetIsolatedGroup X C).history.lower.outerDefects =
      interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C) at hOuter
    have hC : C ∈ interfaceBudgetBaseComponents X := by
      simp [interfaceBudgetBaseComponents]
    apply Finset.mem_biUnion.mpr
    refine ⟨interfaceBudgetIsolatedGroup X C,
      Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_⟩
    rw [hOuter]
    exact hretained

/-- Each decomposed group stays inside any physical patch containing the original history's
component footprints. -/
theorem interfaceBudgetDecomposeGroups_projectedSubset
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    ∀ G ∈ interfaceBudgetDecomposeGroups X,
      interfaceBudgetComponentProjectedFootprint G ⊆ (W : Set _) := by
  classical
  intro G hG
  rcases Finset.mem_image.mp hG with ⟨C, hC, rfl⟩
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup X C) ⊆ (W : Set _)
  rw [interfaceBudgetIsolatedGroup_footprint_eq_component X C]
  exact hX C

/-- Distinct decomposed groups retain disjoint assigned footprints on the common lift. -/
theorem interfaceBudgetDecomposeGroups_liftedDisjoint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ∀ G ∈ interfaceBudgetDecomposeGroups X,
      ∀ H ∈ interfaceBudgetDecomposeGroups X, G ≠ H →
        Disjoint (interfaceProposedGroupFootprint G) (interfaceProposedGroupFootprint H) := by
  classical
  intro G hG H hH hne
  rcases Finset.mem_image.mp hG with ⟨C, hC, rfl⟩
  rcases Finset.mem_image.mp hH with ⟨D, hD, rfl⟩
  have hCD : C ≠ D := by
    intro hEq
    subst D
    exact hne rfl
  rw [interfaceBudgetIsolatedGroup_footprint_eq_component X C,
    interfaceBudgetIsolatedGroup_footprint_eq_component X D]
  exact interfaceBaseFootprintComponents_disjoint X.lower X.verticalDefects C D hCD

/-- Every assigned base footprint is saturated under physical face orbits. Lower histories use
their carried-face transport, and vertical states use the complete dot-and-wall footprint
transport (§3.3.3 [`sec:interface-components`]). -/
theorem interfaceBudgetBaseAssignedFootprint_orbitInvariant
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (d : InterfaceBaseObject h F) (q r : OrientedReferenceFace)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ interfaceBaseAssignedFootprint h F d ↔
      r ∈ interfaceBaseAssignedFootprint h F d := by
  cases d with
  | inl C =>
      unfold interfaceBaseAssignedFootprint historyFootprint
      constructor
      · intro hq
        obtain ⟨e, heC, hq⟩ := Set.mem_iUnion₂.mp hq
        exact Set.mem_iUnion₂.mpr ⟨e, heC,
          (sosGrouping_assignedFootprint_mem_of_orbit_eq h e q r horbit).mp hq⟩
      · intro hr
        obtain ⟨e, heC, hr⟩ := Set.mem_iUnion₂.mp hr
        exact Set.mem_iUnion₂.mpr ⟨e, heC,
          (sosGrouping_assignedFootprint_mem_of_orbit_eq h e q r horbit).mpr hr⟩
  | inr d =>
      exact sosGrouping_axisFootprint_mem_of_orbit_eq 2 φ d.1.support q r horbit

/-- Each base component footprint is saturated under physical face orbits. -/
theorem interfaceBudgetBaseFootprint_orbitInvariant
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (q r : OrientedReferenceFace)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ↔
      r ∈ (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
  unfold interfaceBaseFootprintComponents
  constructor
  · intro hq
    obtain ⟨d, hdC, hq⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨d, hdC,
      (interfaceBudgetBaseAssignedFootprint_orbitInvariant X.lower X.verticalDefects
        d q r horbit).mp hq⟩
  · intro hr
    obtain ⟨d, hdC, hr⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion₂.mpr ⟨d, hdC,
      (interfaceBudgetBaseAssignedFootprint_orbitInvariant X.lower X.verticalDefects
        d q r horbit).mpr hr⟩

/-- Distinct base components remain disjoint after projection to the physical face torus. -/
theorem interfaceBudgetBaseFootprintComponents_projectedDisjoint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (hCD : C ≠ D) :
    Disjoint
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hqC, rfl⟩ ⟨r, hrD, hqr⟩
  have hqOrbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := hqr.symm
  have hqD : q ∈ (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1 :=
    (interfaceBudgetBaseFootprint_orbitInvariant X D q r hqOrbit).mpr hrD
  exact (Set.disjoint_left.mp
    (interfaceBaseFootprintComponents_disjoint X.lower X.verticalDefects C D hCD)) hqC hqD

/-- Projected footprints of distinct decomposed groups are disjoint, so the decomposition is a
member of the exact positive-budget collection carrier. -/
theorem interfaceBudgetDecomposeGroups_projectedDisjoint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ∀ G ∈ interfaceBudgetDecomposeGroups X,
      ∀ H ∈ interfaceBudgetDecomposeGroups X, G ≠ H →
        Disjoint (interfaceBudgetComponentProjectedFootprint G)
          (interfaceBudgetComponentProjectedFootprint H) := by
  classical
  intro G hG H hH hne
  rcases Finset.mem_image.mp hG with ⟨C, hC, rfl⟩
  rcases Finset.mem_image.mp hH with ⟨D, hD, rfl⟩
  have hCD : C ≠ D := by
    intro hEq
    subst D
    exact hne rfl
  change Disjoint
    (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup X C))
    (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup X D))
  rw [interfaceBudgetIsolatedGroup_footprint_eq_component X C,
    interfaceBudgetIsolatedGroup_footprint_eq_component X D]
  exact interfaceBudgetBaseFootprintComponents_projectedDisjoint X C D hCD

/-- Decompose an in-patch history into its isolated base components, with the resulting finite
family packaged in the compatible collection carrier. -/
noncomputable def interfaceBudgetDecomposeCollection
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W := by
  classical
  refine ⟨interfaceBudgetDecomposeGroups X, ?_, ?_⟩
  · exact interfaceBudgetDecomposeGroups_projectedSubset W X hX
  · exact interfaceBudgetDecomposeGroups_projectedDisjoint X

/-- The canonical inserted complete history of a compatible finite collection, selected from the
independent-insertion construction (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceBudgetComposeHistory
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let J := interfaceProposedLowerIndexFinset S.1 G
  let X := interfaceProposedLowerSosFamily S.1 G
  let hdisj := interfaceProposedLowerSosFamily_separated S.1 G hgroups
  let L := sosIndependentInsertedHistory J X hdisj
  let hLocal := interfaceProposedInsertedLower_localAgreement S.1 G hgroups
  exact interfaceProposedCompleteHistory_of_localAgreement S.1 G hgroups L hLocal

/-- The inserted-history witness retains the explicit lower stages, rebased vertical family, and
combined interface patch supplied by independent insertion. -/
theorem interfaceBudgetComposeHistory_spec
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    let I := S.1
    let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
        @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
    let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
    let J := interfaceProposedLowerIndexFinset I G
    let X := interfaceProposedLowerSosFamily I G
    let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
    let L := sosIndependentInsertedHistory J X hdisj
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
      I G hgroups L hLocal
    (interfaceBudgetComposeHistory W S).lower = L ∧
      (interfaceBudgetComposeHistory W S).lower.outerDefects =
        (I.biUnion fun G => G.history.lower.outerDefects) ∧
      (interfaceBudgetComposeHistory W S).lower.intermediate = L.intermediate ∧
      HEq (interfaceBudgetComposeHistory W S).lower.innerDefects L.innerDefects ∧
      (interfaceBudgetComposeHistory W S).lower.finalSurface = L.finalSurface ∧
      HEq (interfaceBudgetComposeHistory W S).verticalDefects V ∧
      (interfaceBudgetComposeHistory W S).interface =
        combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV := by
  classical
  dsimp only [interfaceBudgetComposeHistory]
  refine ⟨rfl, ?_, rfl, HEq.rfl, rfl, HEq.rfl, rfl⟩
  change (interfaceProposedLowerInsertedHistory S.1 (fun G => G)
    (interfaceBudgetCollection_projectedDisjoint_lifted W S)).outerDefects = _
  exact interfaceProposedLowerInsertedHistory_outer_eq S.1 (fun G => G)
    (interfaceBudgetCollection_projectedDisjoint_lifted W S)

/-- Inserting the decomposition recovers the original first recomputed reference surface, since
the isolated lower outer families partition the source outer family. -/
theorem interfaceBudgetComposeDecompose_intermediate
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    (interfaceBudgetComposeHistory W (interfaceBudgetDecomposeCollection W X hX)).lower.intermediate =
      X.lower.intermediate := by
  classical
  let S := interfaceBudgetDecomposeCollection W X hX
  have hinsertOuter := (interfaceBudgetComposeHistory_spec W S).2.1
  have hdecomposeOuter : S.1.biUnion (fun G => G.history.lower.outerDefects) =
      X.lower.outerDefects := by
    change (interfaceBudgetDecomposeGroups X).biUnion
      (fun G => G.history.lower.outerDefects) = X.lower.outerDefects
    exact interfaceBudgetDecomposeGroups_outer_union X
  have hOuter :
      (interfaceBudgetComposeHistory W S).lower.outerDefects = X.lower.outerDefects :=
    hinsertOuter.trans hdecomposeOuter
  calc
    (interfaceBudgetComposeHistory W S).lower.intermediate =
        combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          (interfaceBudgetComposeHistory W S).lower.outerDefects
          (interfaceBudgetComposeHistory W S).lower.outerSeparated :=
      (interfaceBudgetComposeHistory W S).lower.intermediateIsPatch
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 X.lower.outerDefects
          X.lower.outerSeparated :=
      sosGrouping_axisPatch_congr _ _ _ _ hOuter
    _ = X.lower.intermediate := X.lower.intermediateIsPatch.symm

/-- The lower inner family of the insertion of all isolated base components is exactly the
source lower inner family, with each state compared on its support. -/
theorem interfaceBudgetComposeDecompose_innerFamily
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    HEq (interfaceProposedLowerInsertedHistory
      (interfaceBudgetDecomposeCollection W X hX).1
      (fun G => G)
      (interfaceBudgetCollection_projectedDisjoint_lifted W
        (interfaceBudgetDecomposeCollection W X hX))).innerDefects X.lower.innerDefects := by
  classical
  let S := interfaceBudgetDecomposeCollection W X hX
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let houter := sosIndependentOuterFamily_intermediate J F hdisj
  let hHperiodic := Classical.choose houter
  let houterSpec := Classical.choose_spec houter
  let hHmsos := houterSpec.1
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  have hOuter : L.outerDefects = X.lower.outerDefects := by
    calc
      L.outerDefects = I.biUnion (fun K => (G K).history.lower.outerDefects) :=
        interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
      _ = X.lower.outerDefects := by
        simpa [I, G, S, interfaceBudgetDecomposeCollection,
          interfaceBudgetDecomposeGroups] using interfaceBudgetDecomposeGroups_outer_union X
  have hIntermediate : L.intermediate = X.lower.intermediate := by
    calc
      L.intermediate = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          L.outerDefects L.outerSeparated := L.intermediateIsPatch
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.lower.outerDefects X.lower.outerSeparated :=
        sosGrouping_axisPatch_congr _ _ _ _ hOuter
      _ = X.lower.intermediate := X.lower.intermediateIsPatch.symm
  apply sosGrouping_innerFamily_heq_of_stateMatches hIntermediate
  · intro d hd
    change d ∈ Finset.univ.image
      (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos) at hd
    rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
    rcases interfaceProposedLowerInsertedIndex_raw I G J rfl hdisj
        hHperiodic hHmsos a a.1.property with
      ⟨j, hj, e, hSupport, hConfig, _⟩
    rcases Finset.mem_image.mp hj with ⟨C, hC, rfl⟩
    obtain ⟨d, hComponent, hSourceSupport, hSourceConfig⟩ :=
      interfaceBudgetIsolatedHistory_innerDefect_to_source X C e
    have hAllSupport :
        (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos a).support =
          d.val.support := hSupport.trans hSourceSupport
    have hAllConfig : ∀ c : Cube,
        axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
          (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos a).configuration c =
            d.val.configuration c := by
      intro c hc
      have hcE : axisPlanePoint 1 c ∈ axisSupportLift 1 e.val.support := by
        rw [hSourceSupport]
        exact hc
      exact (hConfig c hcE).trans (hSourceConfig c hc)
    have hAllConfig' : ∀ c : Cube,
        axisPlanePoint 1 c ∈ axisSupportLift 1
          (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos a).support →
          (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos a).configuration c =
            d.val.configuration c := by
      intro c hc
      rw [hAllSupport] at hc
      exact hAllConfig c hc
    have hState := sosGrouping_innerDefect_heq_of_supported_values
      hIntermediate _ d.val hAllSupport hAllConfig'
    exact ⟨d.val, d.property, hState⟩
  · intro e he
    let d : HistoryInnerDefect X.lower := ⟨e, he⟩
    let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk (Sum.inr d)))
    have hC : C ∈ interfaceBudgetBaseComponents X := by
      simp [C, interfaceBudgetBaseComponents]
    let Gc := interfaceBudgetIsolatedGroup X C
    have hGc : Gc ∈ I := by
      change Gc ∈ interfaceBudgetDecomposeGroups X
      exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
    obtain ⟨b, hb, hSupport, hConfig⟩ :=
      interfaceProposedLowerRaw_insertedIndex I G hgroups Gc hGc
        hHperiodic hHmsos
        (Classical.choose (interfaceBudgetIsolatedHistory_innerDefect_of_source X d))
    have hSource := Classical.choose_spec
      (interfaceBudgetIsolatedHistory_innerDefect_of_source X d)
    have hSourceSupport :
        (Classical.choose (interfaceBudgetIsolatedHistory_innerDefect_of_source X d)).val.support =
          d.val.support := hSource.1
    have hSourceConfig : ∀ c : Cube,
        axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
          (Classical.choose (interfaceBudgetIsolatedHistory_innerDefect_of_source X d)).val.configuration c =
            d.val.configuration c := hSource.2
    let f := sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos b
    have hf : f ∈ L.innerDefects := by
      change f ∈ Finset.univ.image
        (sosIndependentRebasedInnerDefect J F hdisj hHperiodic hHmsos)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have hAllSupport : f.support = d.val.support := hSupport.trans hSourceSupport
    have hAllConfig : ∀ c : Cube,
        axisPlanePoint 1 c ∈ axisSupportLift 1 d.val.support →
          f.configuration c = d.val.configuration c := by
      intro c hc
      have hcSource : axisPlanePoint 1 c ∈ axisSupportLift 1
          (Classical.choose (interfaceBudgetIsolatedHistory_innerDefect_of_source X d)).val.support := by
        rw [hSourceSupport]
        exact hc
      exact (hConfig c hcSource).trans (hSourceConfig c hc)
    have hAllConfig' : ∀ c : Cube,
        axisPlanePoint 1 c ∈ axisSupportLift 1 f.support →
          f.configuration c = d.val.configuration c := by
      intro c hc
      rw [hAllSupport] at hc
      exact hAllConfig c hc
    exact ⟨f, hf,
      sosGrouping_innerDefect_heq_of_supported_values hIntermediate f d.val
        hAllSupport hAllConfig'⟩

/-- Inserting the isolated components of an in-patch complete history recovers its lower
two-stage history exactly (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetComposeDecompose_lower
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    (interfaceBudgetComposeHistory W (interfaceBudgetDecomposeCollection W X hX)).lower =
      X.lower := by
  classical
  let S := interfaceBudgetDecomposeCollection W X hX
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  have hOuter : L.outerDefects = X.lower.outerDefects := by
    calc
      L.outerDefects = I.biUnion (fun K => (G K).history.lower.outerDefects) :=
        interfaceProposedLowerInsertedHistory_outer_eq I G hgroups
      _ = X.lower.outerDefects := by
        simpa [I, G, S, interfaceBudgetDecomposeCollection,
          interfaceBudgetDecomposeGroups] using interfaceBudgetDecomposeGroups_outer_union X
  have hIntermediate : L.intermediate = X.lower.intermediate := by
    calc
      L.intermediate = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          L.outerDefects L.outerSeparated := L.intermediateIsPatch
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.lower.outerDefects X.lower.outerSeparated :=
        sosGrouping_axisPatch_congr _ _ _ _ hOuter
      _ = X.lower.intermediate := X.lower.intermediateIsPatch.symm
  have hInner : HEq L.innerDefects X.lower.innerDefects :=
    interfaceBudgetComposeDecompose_innerFamily W X hX
  have hLower : L = X.lower := sosGrouping_history_ext L X.lower
    hOuter hIntermediate hInner
  have hCompose : (interfaceBudgetComposeHistory W S).lower = L :=
    (interfaceBudgetComposeHistory_spec W S).1
  exact hCompose.trans hLower

/-- Independent insertion preserves the sum of allocated component energies. -/
theorem interfaceBudgetComposeHistory_energy
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    (interfaceBudgetComposeHistory W S).excess =
      ∑ G ∈ S.1, interfaceProposedGroupEnergy G := by
  classical
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let hins := interfaceProposedGroups_independentInsertion I G hgroups
  rcases Classical.choose_spec hins with
    ⟨hLower, _, _, _, hFinal, _, hInterface, hEnergy⟩
  have hcanon := interfaceBudgetComposeHistory_spec W S
  rcases hcanon with ⟨hCanLower, _, _, _, hCanFinal, _, hCanInterface⟩
  have hLower' : (Classical.choose hins).lower =
      (interfaceBudgetComposeHistory W S).lower := by
    calc
      (Classical.choose hins).lower =
          interfaceProposedLowerInsertedHistory I G hgroups := hLower
      _ = (interfaceBudgetComposeHistory W S).lower := rfl
  have hcompose : (interfaceBudgetComposeHistory W S).excess =
      (Classical.choose hins).excess := by
    rw [CompleteInterfaceHistory.excess_eq_stages,
      CompleteInterfaceHistory.excess_eq_stages]
    rw [hLower', hCanLower, hInterface, hCanInterface]
    simp only [I, G, interfaceProposedLowerInsertedHistory,
      interfaceProposedLowerIndexFinset, interfaceProposedLowerSosFamily,
      interfaceProposedLowerSosFamily_separated]
  calc
    (interfaceBudgetComposeHistory W S).excess =
        ∑ G ∈ I, (G).history.excess := by
          exact hcompose.trans hEnergy
    _ = ∑ G ∈ I, interfaceProposedGroupEnergy G := by
      apply Finset.sum_congr rfl
      intro G hG
      exact (interfaceBudgetGroupEnergy_eq_historyExcess G).symm

/-- Every base object of an inserted history has one input group owner. Assigned footprints stay
inside that group's footprint, so overlap edges cannot connect different input groups. -/
theorem interfaceBudgetComposeHistory_componentOwner
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    ∃ owner : InterfaceBaseObject (interfaceBudgetComposeHistory W S).lower
        (interfaceBudgetComposeHistory W S).verticalDefects →
        {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // G ∈ S.1},
      (∀ d, interfaceBaseAssignedFootprint
        (interfaceBudgetComposeHistory W S).lower
        (interfaceBudgetComposeHistory W S).verticalDefects d ⊆
          interfaceProposedGroupFootprint (owner d).1) ∧
      (∀ a b, (interfaceBaseOverlapGraph
        (interfaceBudgetComposeHistory W S).lower
        (interfaceBudgetComposeHistory W S).verticalDefects).Adj a b → owner a = owner b) := by
  classical
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L := sosIndependentInsertedHistory J X hdisj
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  change ∃ owner : InterfaceBaseObject L V →
      {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // G ∈ I},
      (∀ d, interfaceBaseAssignedFootprint L V d ⊆
        interfaceProposedGroupFootprint (owner d).1) ∧
      (∀ a b, (interfaceBaseOverlapGraph L V).Adj a b → owner a = owner b)
  let e := sosGrouping_insertedLabelEquiv J X hdisj
  let lowerRoot (C : (historyOverlapGraph L).ConnectedComponent) :=
    Classical.choose C.exists_rep
  let lowerRoot_mem (C : (historyOverlapGraph L).ConnectedComponent) :
      lowerRoot C ∈ C.supp := Classical.choose_spec C.exists_rep
  let lowerIndexGroup (a : SosGroupingInsertionIndex J X) :
      {g : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // g ∈ I} :=
    ⟨a.1.1.1, (Finset.mem_sigma.mp a.1.2).1⟩
  let lowerOwner (C : (historyOverlapGraph L).ConnectedComponent) :=
    lowerIndexGroup (e.symm (lowerRoot C))
  let liftVertical (a : InterfaceProposedVerticalIndex I G) :=
    interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (by
      intro c hc
      exact hLocal a c hc)
  have verticalPreimage (d : ↥V) :
      ∃ a : InterfaceProposedVerticalIndex I G, liftVertical a = d.1 := by
    have hd : d.1 ∈ V := d.2
    change d.1 ∈ Finset.univ.image liftVertical at hd
    rcases Finset.mem_image.mp hd with ⟨a, -, ha⟩
    exact ⟨a, ha⟩
  let verticalIndex (d : ↥V) := Classical.choose (verticalPreimage d)
  let verticalOwner (d : ↥V) :
      {g : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // g ∈ I} :=
    (verticalIndex d).1
  let baseOwner : InterfaceBaseObject L V →
      {g : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // g ∈ I} :=
    fun d => Sum.elim lowerOwner verticalOwner d
  have hassignedSubset (d : InterfaceBaseObject L V) :
      interfaceBaseAssignedFootprint L V d ⊆
        interfaceProposedGroupFootprint (baseOwner d).1 := by
    cases d with
    | inl C =>
        intro q hq
        unfold interfaceBaseAssignedFootprint historyFootprint at hq
        obtain ⟨a₀, ha₀C, hq₀⟩ := Set.mem_iUnion₂.mp hq
        let a := e.symm a₀
        let aRoot := e.symm (lowerRoot C)
        have hcompRoot :
            (historyOverlapGraph L).connectedComponentMk (lowerRoot C) = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff C (lowerRoot C)).mp
            (lowerRoot_mem C)
        have hcomp : (historyOverlapGraph L).connectedComponentMk a₀ = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff C a₀).mp ha₀C
        have hreach := SimpleGraph.ConnectedComponent.exact (hcompRoot.trans hcomp.symm)
        have hsame := sosGrouping_insertedReachable_same_owner J X hdisj
          (lowerRoot C) a₀ hreach
        have howner : lowerIndexGroup a = lowerOwner C := by
          apply Subtype.ext
          change a.1.1.1 = aRoot.1.1.1
          dsimp [a, aRoot, lowerOwner, lowerIndexGroup]
          exact congrArg (fun z : {j // j ∈ J} => z.1.1) hsame.symm
        have hlabel := sosGrouping_insertedLabelEquiv_footprint J X hdisj a
        have hround : e a = a₀ := e.apply_symm_apply a₀
        rw [← hround, hlabel] at hq₀
        have hlocal := sosGrouping_localAssignedFootprint_subset J X a hq₀
        change q ∈ interfaceProposedGroupFootprint (lowerOwner C).1
        rw [← howner]
        exact interfaceProposedGroup_lowerFootprint_subset (lowerIndexGroup a).1
          a.1.1.2 hlocal
    | inr d =>
        intro q hq
        let a := verticalIndex d
        have ha : liftVertical a = d.1 := Classical.choose_spec (verticalPreimage d)
        have howner : verticalOwner d = a.1 := rfl
        have hsupp : d.1.support = a.2.val.support := by
          have h₁ := congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface => z.support)
            ha.symm
          have h₂ := interfaceProposedRebasedVerticalDefect_of_localAgreement_support
            L a.2.val (hLocal a)
          exact h₁.trans h₂
        change q ∈ axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2 d.1.support)) at hq
        change q ∈ interfaceProposedGroupFootprint (verticalOwner d).1
        rw [hsupp] at hq
        rw [howner]
        exact interfaceProposedGroup_verticalFootprint_subset a.1.1 a.2 hq
  have hadjOwner (a b : InterfaceBaseObject L V)
      (hab : (interfaceBaseOverlapGraph L V).Adj a b) : baseOwner a = baseOwner b := by
    obtain ⟨_, ⟨q, hqa, hqb⟩⟩ := hab
    by_contra hne
    have hraw : (baseOwner a).1 ≠ (baseOwner b).1 := by
      intro heq
      exact hne (Subtype.ext heq)
    exact (Set.disjoint_left.mp
      (hgroups (baseOwner a).1 (baseOwner a).2 (baseOwner b).1 (baseOwner b).2 hraw))
      (hassignedSubset a hqa) (hassignedSubset b hqb)
  exact ⟨baseOwner, hassignedSubset, hadjOwner⟩

/-- The composed history's every base-component footprint lies in the requested patch. -/
theorem interfaceBudgetComposeHistory_footprintsIn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    (interfaceBudgetComposeHistory W S).FootprintsIn (W : Set _) := by
  classical
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let J := interfaceProposedLowerIndexFinset I G
  let X := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G
    (interfaceBudgetCollection_projectedDisjoint_lifted W S)
  let L := sosIndependentInsertedHistory J X hdisj
  let hLocal := interfaceProposedInsertedLower_localAgreement I G
    (interfaceBudgetCollection_projectedDisjoint_lifted W S)
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  obtain ⟨owner, hassigned, hadj⟩ := interfaceBudgetComposeHistory_componentOwner W S
  change ∀ C : (interfaceBaseOverlapGraph L V).ConnectedComponent,
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      (interfaceBaseFootprintComponents L V C).1 ⊆ (W : Set _)
  have pathOwner : ∀ {a b : InterfaceBaseObject L V},
      (interfaceBaseOverlapGraph L V).Reachable a b → owner a = owner b := by
    intro a b hab
    obtain ⟨p⟩ := hab
    induction p with
    | nil => rfl
    | @cons a b c hab p ih => exact (hadj a b hab).trans ih
  intro C
  obtain ⟨d₀, hd₀⟩ := C.exists_rep
  have hcomponentSubset :
      (interfaceBaseFootprintComponents L V C).1 ⊆
        interfaceProposedGroupFootprint (owner d₀).1 := by
    intro q hq
    unfold interfaceBaseFootprintComponents at hq
    obtain ⟨d, hdC, hqd⟩ := Set.mem_iUnion₂.mp hq
    have hcomp₀ := (SimpleGraph.ConnectedComponent.mem_supp_iff C d₀).mp hd₀
    have hcomp := (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp hdC
    have hreach := SimpleGraph.ConnectedComponent.exact (hcomp₀.trans hcomp.symm)
    have hsame : owner d₀ = owner d := pathOwner hreach
    have hqdGroup := hassigned d hqd
    rw [← hsame] at hqdGroup
    exact hqdGroup
  intro z hz
  obtain ⟨q, hq, rfl⟩ := hz
  have hgroup := S.2.1 (owner d₀).1 (owner d₀).2
  exact hgroup ⟨q, hcomponentSubset hq, rfl⟩

/-- Every actual base component has a nonempty assigned footprint. This makes the component
footprint a faithful label even when its union wraps around the periodic quotient. -/
theorem interfaceBudgetBaseFootprintComponents_nonempty
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1.Nonempty := by
  obtain ⟨d, hd⟩ := C.exists_rep
  cases d with
  | inl D =>
      obtain ⟨q, hq⟩ := historyFootprint_nonempty X.lower D
      exact ⟨q, Set.mem_iUnion₂.mpr ⟨Sum.inl D, hd, hq⟩⟩
  | inr d =>
      have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
        (Classical.choose φ.2) φ.1 (Classical.choose_spec φ.2) 2
      obtain ⟨q, hq⟩ := axisReferenceFootprint_nonempty 2 φ.1 hφ.2.2 hends
        (axisSupportLift 2 d.val.support)
        (axisSupportLift_nonempty 2 d.val.support
          (X.verticalNonempty d.val d.property))
      exact ⟨q, Set.mem_iUnion₂.mpr ⟨Sum.inr d, hd, hq⟩⟩

/-- Distinct base overlap components yield distinct isolated group histories. The assigned
footprints are disjoint, and each is nonempty. -/
theorem interfaceBudgetIsolatedGroup_injective
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Function.Injective (interfaceBudgetIsolatedGroup X) := by
  intro C D hCD
  by_contra hne
  have hfoot :
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 =
        (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1 := by
    simpa only [interfaceBudgetIsolatedGroup_footprint_eq_component] using
      congrArg interfaceProposedGroupFootprint hCD
  obtain ⟨q, hq⟩ := interfaceBudgetBaseFootprintComponents_nonempty X C
  have hqD : q ∈ (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1 :=
    hfoot ▸ hq
  exact (Set.disjoint_left.mp
    (interfaceBaseFootprintComponents_disjoint X.lower X.verticalDefects C D hne)) hq hqD

/-- The decomposition retains one distinct proposed group for every base overlap component. -/
theorem interfaceBudgetDecomposeGroups_card
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (interfaceBudgetDecomposeGroups X).card = (interfaceBudgetBaseComponents X).card := by
  classical
  simp only [interfaceBudgetDecomposeGroups]
  exact Finset.card_image_of_injective _ (interfaceBudgetIsolatedGroup_injective X)

/-- Complete histories are determined by their lower history, vertical state family, and
combined interface; all remaining fields certify those data. -/
theorem interfaceBudgetCompleteHistory_ext
    (X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hLower : X.lower = Y.lower)
    (hVertical : HEq X.verticalDefects Y.verticalDefects)
    (hInterface : X.interface = Y.interface) : X = Y := by
  cases X with
  | mk lower verticalDefects verticalNonempty verticalSeparated interface
      interfaceAdmissible interfaceIsPatch verticalTetris =>
    cases Y with
    | mk lower' verticalDefects' verticalNonempty' verticalSeparated' interface'
        interfaceAdmissible' interfaceIsPatch' verticalTetris' =>
      cases hLower
      cases hVertical
      cases hInterface
      rfl

end
end TiltedIsing.Impl.Interface

end
