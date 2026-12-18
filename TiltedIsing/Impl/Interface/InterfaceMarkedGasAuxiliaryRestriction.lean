-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Ownership of changed cubes under auxiliary history restriction -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ : Cube → Bool}

private theorem rebase_on_support
    {F : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F)
    (τ' : Cube → Bool) {d : CylAxisDefect P i τ} (hd : d ∈ F) {c : Cube}
    (hc : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support) :
    rebaseCylAxisDefectPatch F hF τ' c = d.configuration c := by
  rw [rebaseCylAxisDefectPatch, ite_eq_left ⟨d, hd, hc⟩]
  exact combineCylAxisDefectFamily_eq_on_support F hF d hd c hc

private theorem rebase_off_support
    {F : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (c : Cube)
    (hc : ¬ ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support) :
    rebaseCylAxisDefectPatch F hF τ' c = τ' c := by
  rw [rebaseCylAxisDefectPatch, ite_eq_right hc]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

private theorem auxiliaryRestrictedIntermediate_owner
    (keep : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube)
    (hc : cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep c ≠
      auxiliaryReference S c) :
    ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
      cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects
        (fun D => D = B) c =
      cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  have ht : ∃ d ∈ cylInterfaceRetainedOuterDefects H F keep,
      axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.support := by
    by_contra hn
    exact hc (combineCylAxisDefectFamily_eq_off_support _
      (cylInterfaceRetainedOuterDefects_separated H F keep) c (fun d hd hdC => hn ⟨d, hd, hdC⟩))
  obtain ⟨d, hd, hcd⟩ := ht
  obtain ⟨hdH, hdKeep⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hb⟩ := hdKeep
  let B := (cylInterfaceBaseOverlapGraph H F).connectedComponentMk
    (cylInterfaceLowerBaseObject H F (Sum.inl ⟨d, hdH⟩))
  have hdB : d ∈ cylInterfaceRetainedOuterDefects H F (fun D => D = B) :=
    Finset.mem_filter.mpr ⟨hdH, hdH, rfl⟩
  refine ⟨B, hb, ?_⟩
  exact (combineCylAxisDefectFamily_eq_on_support _ _ d hdB c hcd).trans
    (combineCylAxisDefectFamily_eq_on_support _ _ d hd c hcd).symm

private theorem auxiliaryRestrictedOutput_owner
    (keep : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube)
    (hc : cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep c ≠
      auxiliaryReference S c) :
    ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
      cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects
        (fun D => D = B) c =
      cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  by_cases ht : ∃ d ∈ cylInterfaceRetainedInnerDefects H F keep,
      axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.support
  · obtain ⟨d, hd, hcd⟩ := ht
    obtain ⟨hdH, hdKeep⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hb⟩ := hdKeep
    let B := (cylInterfaceBaseOverlapGraph H F).connectedComponentMk
      (cylInterfaceLowerBaseObject H F (Sum.inr ⟨d, hdH⟩))
    have hdB : d ∈ cylInterfaceRetainedInnerDefects H F (fun D => D = B) :=
      Finset.mem_filter.mpr ⟨hdH, hdH, rfl⟩
    refine ⟨B, hb, ?_⟩
    exact (rebase_on_support _ _ hdB hcd).trans (rebase_on_support _ _ hd hcd).symm
  · have hkeep := rebase_off_support (cylInterfaceRetainedInnerDefects_separated H F keep)
      (cylInterfaceRestrictedIntermediate H F keep) c ht
    obtain ⟨B, hb, hB⟩ := auxiliaryRestrictedIntermediate_owner X keep c (hkeep ▸ hc)
    have htB : ¬ ∃ d ∈ cylInterfaceRetainedInnerDefects H F (fun D => D = B),
        axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.support := by
      rintro ⟨d, hd, hcd⟩
      obtain ⟨hdH, hmem, heq⟩ := Finset.mem_filter.mp hd
      exact ht ⟨d, Finset.mem_filter.mpr ⟨hdH, hmem, heq ▸ hb⟩, hcd⟩
    have hiso := rebase_off_support (cylInterfaceRetainedInnerDefects_separated H F (fun D => D = B))
      (cylInterfaceRestrictedIntermediate H F (fun D => D = B)) c htB
    exact ⟨B, hb, hiso.trans (hB.trans hkeep.symm)⟩

/-- Every changed spin of a restricted auxiliary interface already occurs in the interface
reconstructed from one retained base component on the same matching cylinder. -/
theorem auxiliaryRestrictedInterface_owner
    (keep : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube)
    (hc : cylInterfaceRestrictedInterface X.history keep c ≠ auxiliaryReference S c) :
    ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
      cylInterfaceRestrictedInterface X.history (fun D => D = B) c =
        cylInterfaceRestrictedInterface X.history keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  by_cases ht : ∃ d ∈ cylInterfaceRetainedVerticalDefects X.history keep,
      axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support
  · obtain ⟨d, hd, hcd⟩ := ht
    obtain ⟨hdF, hdKeep⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hb⟩ := hdKeep
    let B := (cylInterfaceBaseOverlapGraph H F).connectedComponentMk (Sum.inr ⟨d, hdF⟩)
    have hdB : d ∈ cylInterfaceRetainedVerticalDefects X.history (fun D => D = B) :=
      Finset.mem_filter.mpr ⟨hdF, hdF, rfl⟩
    refine ⟨B, hb, ?_⟩
    exact (rebase_on_support _ _ hdB hcd).trans (rebase_on_support _ _ hd hcd).symm
  · have hkeep := rebase_off_support (cylInterfaceRetainedVerticalDefects_separated X.history keep)
      (cylInterfaceRestrictedOutput H F keep) c ht
    obtain ⟨B, hb, hB⟩ := auxiliaryRestrictedOutput_owner X keep c (hkeep ▸ hc)
    have htB : ¬ ∃ d ∈ cylInterfaceRetainedVerticalDefects X.history (fun D => D = B),
        axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support := by
      rintro ⟨d, hd, hcd⟩
      obtain ⟨hdF, hmem, heq⟩ := Finset.mem_filter.mp hd
      exact ht ⟨d, Finset.mem_filter.mpr ⟨hdF, hmem, heq ▸ hb⟩, hcd⟩
    have hiso := rebase_off_support
      (cylInterfaceRetainedVerticalDefects_separated X.history (fun D => D = B))
      (cylInterfaceRestrictedOutput H F (fun D => D = B)) c htB
    exact ⟨B, hb, hiso.trans (hB.trans hkeep.symm)⟩

private theorem rebase_to_same_reference
    {F : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F) :
    rebaseCylAxisDefectPatch F hF τ = combineCylAxisDefectFamily P i τ F hF := by
  funext c
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · rw [rebaseCylAxisDefectPatch, ite_eq_left h]
  · rw [rebase_off_support hF τ c h, combineCylAxisDefectFamily_eq_off_support F hF c (fun d hd hdC => h ⟨d, hd, hdC⟩)]

/-- Retaining all base components reconstructs all three actual auxiliary stages. -/
theorem auxiliaryRestrictedStages_all :
    cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects
        (fun _ => True) = X.history.lower.intermediate ∧
      cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects
        (fun _ => True) = X.history.lower.finalSurface ∧
      cylInterfaceRestrictedInterface X.history (fun _ => True) = X.history.interface := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  have hOuter : cylInterfaceRetainedOuterDefects H F (fun _ => True) = H.outerDefects := by
    ext d
    simp [cylInterfaceRetainedOuterDefects]
  have hInner : cylInterfaceRetainedInnerDefects H F (fun _ => True) = H.innerDefects := by
    ext d
    simp [cylInterfaceRetainedInnerDefects]
  have hVertical : cylInterfaceRetainedVerticalDefects X.history (fun _ => True) = F := by
    ext d
    simp [cylInterfaceRetainedVerticalDefects, F]
  have hIntermediate : cylInterfaceRestrictedIntermediate H F (fun _ => True) = H.intermediate := by
    unfold cylInterfaceRestrictedIntermediate
    rw [H.intermediateIsPatch]
    congr 1
  have hOutput : cylInterfaceRestrictedOutput H F (fun _ => True) = H.finalSurface := by
    unfold cylInterfaceRestrictedOutput
    rw [hIntermediate, rebase_to_same_reference, H.finalIsPatch]
    congr 1
  refine ⟨hIntermediate, hOutput, ?_⟩
  unfold cylInterfaceRestrictedInterface
  change rebaseCylAxisDefectPatch _ _ (cylInterfaceRestrictedOutput H F (fun _ => True)) = _
  rw [hOutput, rebase_to_same_reference, X.history.interfaceIsPatch]
  congr 1

/-- Retaining all base components reconstructs the actual auxiliary interface. -/
theorem auxiliaryRestrictedInterface_all :
    cylInterfaceRestrictedInterface X.history (fun _ => True) = X.history.interface :=
  (auxiliaryRestrictedStages_all X).2.2

/-- A reference face whose projection meets a changed cube in the restricted auxiliary
interface belongs to the expanded footprint of a retained component. -/
theorem auxiliaryRestrictedInterface_changedCube_mem_footprint
    (keep : AuxiliaryHistoryBaseComponent X → Prop) (c : Cube)
    (hc : cylInterfaceRestrictedInterface X.history keep c ≠ auxiliaryReference S c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
      cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryHistoryExpandedFootprint X B := by
  obtain ⟨B, hB, hiso⟩ := auxiliaryRestrictedInterface_owner X keep c hc
  refine ⟨B, hB, ?_⟩
  rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
  refine ⟨q, ⟨hq, v, hvq, Or.inr ⟨c, ?_, hvc⟩⟩, rfl⟩
  exact fun h => hc (hiso.symm.trans h)

/-- At each actual auxiliary stage, every reference tile meeting the projection
of a changed cube belongs to the expanded footprint of some base component. -/
theorem auxiliaryHistory_stageChange_mem_expandedFootprint
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨
      σ = X.history.interface)
    (c : Cube) (hc : σ c ≠ auxiliaryReference S c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    ∃ B : AuxiliaryHistoryBaseComponent X,
      cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryHistoryExpandedFootprint X B := by
  obtain ⟨hI, hF, hX⟩ := auxiliaryRestrictedStages_all X
  rcases hσ with rfl | rfl | rfl
  · rw [← hI] at hc
    obtain ⟨B, _, hB⟩ := auxiliaryRestrictedIntermediate_owner X (fun _ => True) c hc
    refine ⟨B, ?_⟩
    rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
    exact ⟨q, ⟨hq, v, hvq, Or.inl (Or.inl (Or.inr
      ⟨c, fun h => hc (hB.symm.trans h), hvc⟩))⟩, rfl⟩
  · rw [← hF] at hc
    obtain ⟨B, _, hB⟩ := auxiliaryRestrictedOutput_owner X (fun _ => True) c hc
    refine ⟨B, ?_⟩
    rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
    exact ⟨q, ⟨hq, v, hvq, Or.inl (Or.inr ⟨c, fun h => hc (hB.symm.trans h), hvc⟩)⟩, rfl⟩
  · rw [← hX] at hc
    obtain ⟨B, _, hB⟩ :=
      auxiliaryRestrictedInterface_changedCube_mem_footprint X (fun _ => True) c hc hq hvq hvc
    exact ⟨B, hB⟩

/-- Retaining no base components gives the reference surface. -/
theorem auxiliaryRestrictedInterface_none :
    cylInterfaceRestrictedInterface X.history (fun _ => False) = auxiliaryReference S := by
  funext c
  simp [cylInterfaceRestrictedInterface, cylInterfaceRestrictedOutput,
    cylInterfaceRestrictedIntermediate, cylInterfaceRetainedVerticalDefects,
    cylInterfaceRetainedInnerDefects, cylInterfaceRetainedOuterDefects,
    rebaseCylAxisDefectPatch, combineCylAxisDefectFamily]

end
end TiltedIsing.Impl.Interface
