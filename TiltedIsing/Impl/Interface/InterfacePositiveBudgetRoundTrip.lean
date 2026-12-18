-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetRoundTripComponents

/-! # Round trips for interface history/component decomposition

The complete-history round trip uses the exact finite insertion carrier and the deletion
correspondence for both lower and third-stage defect states (the proof of Lemma 3.24 [`lem:interface-components`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem interfaceBudgetInsertedGroup_verticalFamily_eq_of_lower
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I})
    (hLower : (interfaceBudgetIsolatedHistory
        (interfaceProposedCompleteHistory_of_localAgreement I G hgroups
          (interfaceProposedLowerInsertedHistory I G hgroups)
          (interfaceProposedInsertedLower_localAgreement I G hgroups))
        (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)).lower =
      (G i.1).history.lower) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
    let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
    HEq (interfaceBudgetIsolatedHistory H
      (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)).verticalDefects
      (G i.1).history.verticalDefects := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let Y := interfaceBudgetIsolatedHistory H C
  let eObjects := Classical.choose
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)
  let verticalIndex := (Classical.choose_spec
    (interfaceBudgetInsertedBaseObjectsEquiv_of_localAgreement I G hgroups hLocal)).2.2
  let rebased (a : InterfaceProposedVerticalIndex I G) :=
    interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (hLocal a)
  have hFinal : Y.lower.finalSurface = (G i.1).history.lower.finalSurface :=
    congrArg twoStepHistory.finalSurface hLower
  apply HEq.symm
  apply interfaceBudgetAxisTwoFamily_heq_of_stateMatches hFinal.symm
  · intro d hd
    let δ : ↥(G i.1).history.verticalDefects := ⟨d, hd⟩
    let a : InterfaceProposedVerticalIndex I G := ⟨i, δ⟩
    let v := rebased a
    have hv : v ∈ V := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    let obj : InterfaceBaseObject L V := Sum.inr ⟨v, hv⟩
    have hindex := verticalIndex a
    have hcomponent :
        (interfaceBaseOverlapGraph L V).connectedComponentMk obj = C := by
      calc
        (interfaceBaseOverlapGraph L V).connectedComponentMk obj =
            interfaceBudgetInsertedBaseComponentsEquiv I G hgroups
              (eObjects.symm obj).1 :=
          interfaceBudgetInsertedBaseComponent_eq_owner I G hgroups obj
        _ = C := congrArg (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups) hindex
    have hSource := interfaceBudgetIsolatedVerticalDefect_of_source_in_component H C
      ⟨v, hv⟩ hcomponent
    rcases hSource with ⟨eY, hs, hSourceConfig⟩
    have hSupport : eY.1.support = d.support := by
      calc
        eY.1.support = v.support := hs
        _ = d.support := interfaceProposedRebasedVerticalDefect_of_localAgreement_support
          L δ.val (hLocal a)
    have hConfig : ∀ c : Cube,
        axisPlanePoint 2 c ∈ axisSupportLift 2 d.support →
          eY.1.configuration c = d.configuration c := by
      intro c hc
      have hcV : axisPlanePoint 2 c ∈ axisSupportLift 2 v.support := by
        rw [interfaceProposedRebasedVerticalDefect_of_localAgreement_support L δ.val (hLocal a)]
        exact hc
      exact (hSourceConfig c hcV).trans
        (interfaceBudgetRebasedVertical_value_on_support L δ.val (hLocal a) c hc)
    exact ⟨eY.1, eY.2,
      interfaceBudgetAxisTwoDefect_heq_of_supported_values hFinal.symm d eY.1
        hSupport.symm (fun c hc => (hConfig c hc).symm)⟩
  · intro d hd
    let eY : ↥Y.verticalDefects := ⟨d, hd⟩
    obtain ⟨v, hcomponent, hs, hSourceConfig⟩ :=
      interfaceBudgetIsolatedHistory_verticalDefect_to_source H C eY
    let obj : InterfaceBaseObject L V := Sum.inr v
    have hObjMem : obj ∈ C.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C obj).mpr hcomponent
    have howner := interfaceBudgetInsertedBaseComponent_owner I G hgroups i obj hObjMem
    have hv : v.1 ∈ V := v.2
    change v.1 ∈ Finset.univ.image rebased at hv
    rcases Finset.mem_image.mp hv with ⟨a, -, ha⟩
    have hObjEq : Sum.inr ⟨rebased a,
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩ = obj := by
      apply congrArg Sum.inr
      exact Subtype.ext ha
    have hownerA :
        (eObjects.symm (Sum.inr ⟨rebased a,
          Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)).1 = i := by
      rw [hObjEq]
      exact howner
    have hindex := verticalIndex a
    have hai : a.1 = i := hindex.symm.trans hownerA
    cases hai
    have hVSupport : v.1.support = a.2.val.support := by
      calc
        v.1.support = (rebased a).support :=
          (congrArg AxisTorusDefect.support ha).symm
        _ = a.2.val.support :=
          interfaceProposedRebasedVerticalDefect_of_localAgreement_support
            L a.2.val (hLocal a)
    have hSupport : d.support = a.2.val.support := hs.trans hVSupport
    have hVConfig (c : Cube) : v.1.configuration c = (rebased a).configuration c :=
      congrArg (fun z : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface => z.configuration c)
        ha.symm
    have hConfig : ∀ c : Cube,
        axisPlanePoint 2 c ∈ axisSupportLift 2 a.2.val.support →
          d.configuration c = a.2.val.configuration c := by
      intro c hc
      have hcV : axisPlanePoint 2 c ∈ axisSupportLift 2 v.1.support := by
        rw [hVSupport]
        exact hc
      exact ((hSourceConfig c hcV).trans (hVConfig c)).trans
        (interfaceBudgetRebasedVertical_value_on_support L a.2.val (hLocal a) c hc)
    exact ⟨a.2.val, a.2.property,
      interfaceBudgetAxisTwoDefect_heq_of_supported_values hFinal.symm a.2.val d
        hSupport.symm (fun c hc => (hConfig c hc).symm)⟩

/-- Once the retained lower history is identified, deletion recovers the entire original input
group history. The vertical states are identified by their supports and supported values, and the
interface follows from the patch identities (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetInsertedGroup_history_eq_of_lower
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I})
    (hLower : (interfaceBudgetIsolatedHistory
        (interfaceProposedCompleteHistory_of_localAgreement I G hgroups
          (interfaceProposedLowerInsertedHistory I G hgroups)
          (interfaceProposedInsertedLower_localAgreement I G hgroups))
        (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i)).lower =
      (G i.1).history.lower) :
    interfaceBudgetIsolatedHistory
        (interfaceProposedCompleteHistory_of_localAgreement I G hgroups
          (interfaceProposedLowerInsertedHistory I G hgroups)
          (interfaceProposedInsertedLower_localAgreement I G hgroups))
        (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i) =
      (G i.1).history := by
  classical
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let Y := interfaceBudgetIsolatedHistory H C
  have hVertical : HEq Y.verticalDefects (G i.1).history.verticalDefects :=
    interfaceBudgetInsertedGroup_verticalFamily_eq_of_lower I G hgroups i hLower
  have hFinal : Y.lower.finalSurface = (G i.1).history.lower.finalSurface :=
    congrArg twoStepHistory.finalSurface hLower
  have hCast := congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hFinal.symm
  have hCastFamily := interfaceBudgetFinsetMapCast_heq hFinal.symm
    (G i.1).history.verticalDefects
  have hFamilyCast : HEq Y.verticalDefects
      ((G i.1).history.verticalDefects.map
        (Equiv.cast hCast).toEmbedding) := hVertical.trans hCastFamily
  have hFamilyEq : Y.verticalDefects =
      (G i.1).history.verticalDefects.map (Equiv.cast hCast).toEmbedding :=
    eq_of_heq hFamilyCast
  have hCastSeparated : AxisDefectFamilySeparated
      ((G i.1).history.verticalDefects.map (Equiv.cast hCast).toEmbedding) := by
    rw [← hFamilyEq]
    exact Y.verticalSeparated
  have hInterface : Y.interface = (G i.1).history.interface := by
    calc
      Y.interface = combineAxisDefectFamily n Θ₁ Θ₂ 2 Y.lower.finalSurface
          Y.verticalDefects Y.verticalSeparated := Y.interfaceIsPatch
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 2 Y.lower.finalSurface
          ((G i.1).history.verticalDefects.map (Equiv.cast hCast).toEmbedding)
          hCastSeparated :=
        sosGrouping_axisPatch_congr _ _ Y.verticalSeparated hCastSeparated hFamilyEq
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 2 (G i.1).history.lower.finalSurface
          (G i.1).history.verticalDefects (G i.1).history.verticalSeparated :=
        interfaceBudgetAxisTwoPatch_cast hFinal.symm
          (G i.1).history.verticalDefects (G i.1).history.verticalSeparated hCastSeparated
      _ = (G i.1).history.interface := (G i.1).history.interfaceIsPatch.symm
  exact interfaceBudgetCompleteHistory_ext Y (G i.1).history hLower hVertical hInterface

/-- Inserting the isolated base components recovers the complete third-stage family, with each
vertical state matched by its support and values (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetComposeDecompose_verticalFamily
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    let S := interfaceBudgetDecomposeCollection W X hX
    let I := S.1
    let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
        @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
    let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    HEq (interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal)
      X.verticalDefects := by
  classical
  let S := interfaceBudgetDecomposeCollection W X hX
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  have hComposeLower : (interfaceBudgetComposeHistory W S).lower = X.lower :=
    interfaceBudgetComposeDecompose_lower W X hX
  have hComposeSpec := interfaceBudgetComposeHistory_spec W S
  have hComposeLowerL : (interfaceBudgetComposeHistory W S).lower = L := hComposeSpec.1
  have hLower : L = X.lower := hComposeLowerL.symm.trans hComposeLower
  have hFinal : L.finalSurface = X.lower.finalSurface := congrArg twoStepHistory.finalSurface hLower
  have hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate J F hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    L.intermediatePeriodic
  have hHmsos : IsHMSOSSurface (sosIndependentIntermediate J F hdisj) :=
    L.intermediateHmsos
  apply interfaceBudgetAxisTwoFamily_heq_of_stateMatches hFinal
  · intro v hv
    change v ∈ Finset.univ.image
      (fun a : InterfaceProposedVerticalIndex I G =>
        interfaceProposedRebasedVerticalDefect_of_localAgreement L a.2.val (hLocal a)) at hv
    rcases Finset.mem_image.mp hv with ⟨a, -, rfl⟩
    rcases a with ⟨⟨g, hg⟩, e⟩
    rcases Finset.mem_image.mp hg with ⟨C, hC, hGroup⟩
    cases hGroup
    let a' : InterfaceProposedVerticalIndex I G :=
      ⟨⟨interfaceBudgetIsolatedGroup X C, hg⟩, e⟩
    obtain ⟨d, hcomponent, hSourceSupport, hSourceConfig⟩ :=
      interfaceBudgetIsolatedHistory_verticalDefect_to_source X C e
    let v := interfaceProposedRebasedVerticalDefect_of_localAgreement L e.val (hLocal a')
    have hVSupport := interfaceProposedRebasedVerticalDefect_of_localAgreement_support
      L e.val (hLocal a')
    have hSupport : v.support = d.1.support := hVSupport.trans hSourceSupport
    have hConfig : ∀ c : Cube,
        axisPlanePoint 2 c ∈ axisSupportLift 2 v.support →
          v.configuration c = d.1.configuration c := by
      intro c hc
      have hcGroup : axisPlanePoint 2 c ∈ axisSupportLift 2 e.val.support := by
        rw [hVSupport] at hc
        exact hc
      have hcSource : axisPlanePoint 2 c ∈ axisSupportLift 2 d.1.support := by
        rw [← hSourceSupport]
        exact hcGroup
      exact (interfaceBudgetRebasedVertical_value_on_support L e.val (hLocal a') c hcGroup).trans
        (hSourceConfig c hcSource)
    exact ⟨d.1, d.2,
      interfaceBudgetAxisTwoDefect_heq_of_supported_values hFinal v d.1 hSupport hConfig⟩
  · intro d hd
    let δ : ↥X.verticalDefects := ⟨d, hd⟩
    let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr δ)
    have hC : C ∈ interfaceBudgetBaseComponents X := by
      simp [C, interfaceBudgetBaseComponents]
    let Gc := interfaceBudgetIsolatedGroup X C
    have hGc : Gc ∈ I := by
      change Gc ∈ interfaceBudgetDecomposeGroups X
      exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
    obtain ⟨e, hSourceSupport, hSourceConfig⟩ :=
      interfaceBudgetIsolatedHistory_verticalDefect_of_source X δ
    let i : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // G ∈ I} := ⟨Gc, hGc⟩
    let a : InterfaceProposedVerticalIndex I G := ⟨i, e⟩
    let v := interfaceProposedRebasedVerticalDefect_of_localAgreement L e.val (hLocal a)
    have hv : v ∈ V := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hVSupport := interfaceProposedRebasedVerticalDefect_of_localAgreement_support
      L e.val (hLocal a)
    have hSupport : v.support = δ.1.support := hVSupport.trans hSourceSupport
    have hConfig : ∀ c : Cube,
        axisPlanePoint 2 c ∈ axisSupportLift 2 v.support →
          v.configuration c = δ.1.configuration c := by
      intro c hc
      have hcGroup : axisPlanePoint 2 c ∈ axisSupportLift 2 e.val.support := by
        rw [hVSupport] at hc
        exact hc
      have hcSource : axisPlanePoint 2 c ∈ axisSupportLift 2 δ.1.support := by
        rw [← hSourceSupport]
        exact hcGroup
      exact (interfaceBudgetRebasedVertical_value_on_support L e.val (hLocal a) c hcGroup).trans
        (hSourceConfig c hcSource)
    exact ⟨v, hv,
      interfaceBudgetAxisTwoDefect_heq_of_supported_values hFinal v δ.1 hSupport hConfig⟩

/-- Inserting the isolated base components recovers the complete history (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetComposeDecompose_history
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    interfaceBudgetComposeHistory W (interfaceBudgetDecomposeCollection W X hX) = X := by
  classical
  let S := interfaceBudgetDecomposeCollection W X hX
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let J := interfaceProposedLowerIndexFinset I G
  let F := interfaceProposedLowerSosFamily I G
  let hdisj := interfaceProposedLowerSosFamily_separated I G hgroups
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement I G hgroups L hLocal
  have hLower : (interfaceBudgetComposeHistory W S).lower = X.lower :=
    interfaceBudgetComposeDecompose_lower W X hX
  have hVsource := interfaceBudgetComposeDecompose_verticalFamily W X hX
  rcases interfaceBudgetComposeHistory_spec W S with
    ⟨hLowerL, _, _, _, _, hVcompose, hInterfaceCompose⟩
  have hVertical : HEq (interfaceBudgetComposeHistory W S).verticalDefects X.verticalDefects :=
    hVcompose.trans hVsource
  have hFinal : L.finalSurface = X.lower.finalSurface := by
    have hL : L = X.lower := hLowerL.symm.trans hLower
    exact congrArg twoStepHistory.finalSurface hL
  have hcastFamily := interfaceBudgetFinsetMapCast_heq hFinal.symm X.verticalDefects
  have hfamilyCast : HEq V
      (X.verticalDefects.map
        (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hFinal.symm)).toEmbedding) :=
    hVsource.trans hcastFamily
  have hfamilyEq : V = X.verticalDefects.map
      (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hFinal.symm)).toEmbedding :=
    eq_of_heq hfamilyCast
  have hCastSeparated : AxisDefectFamilySeparated
      (X.verticalDefects.map
        (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hFinal.symm)).toEmbedding) := by
    rw [← hfamilyEq]
    exact hV
  have hPatch : (interfaceBudgetComposeHistory W S).interface = X.interface := by
    calc
      (interfaceBudgetComposeHistory W S).interface =
          combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV := hInterfaceCompose
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface
          (X.verticalDefects.map
            (Equiv.cast (congrArg (AxisTorusDefect n Θ₁ Θ₂ 2) hFinal.symm)).toEmbedding)
          hCastSeparated :=
        sosGrouping_axisPatch_congr _ _ hV hCastSeparated hfamilyEq
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 2 X.lower.finalSurface X.verticalDefects
          X.verticalSeparated := interfaceBudgetAxisTwoPatch_cast hFinal.symm
            X.verticalDefects X.verticalSeparated hCastSeparated
      _ = X.interface := X.interfaceIsPatch.symm
  exact interfaceBudgetCompleteHistory_ext
    (interfaceBudgetComposeHistory W S) X hLower hVertical hPatch

/-- Decomposition preserves the complete excess by the insertion energy identity and the history
round trip (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetDecomposeCollection_energy
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hX : X.FootprintsIn (W : Set _)) :
    X.excess = ∑ G ∈ (interfaceBudgetDecomposeCollection W X hX).1,
      interfaceProposedGroupEnergy G := by
  calc
    X.excess =
        (interfaceBudgetComposeHistory W (interfaceBudgetDecomposeCollection W X hX)).excess :=
      congrArg CompleteInterfaceHistory.excess
        (interfaceBudgetComposeDecompose_history W X hX).symm
    _ = ∑ G ∈ (interfaceBudgetDecomposeCollection W X hX).1,
        interfaceProposedGroupEnergy G :=
      interfaceBudgetComposeHistory_energy W (interfaceBudgetDecomposeCollection W X hX)

end
end TiltedIsing.Impl.Interface

end
