-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRegrouping
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Ownership of changed cubes under lift-first auxiliary history restriction -/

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

private theorem auxiliaryLiftFirstRestrictedIntermediate_owner
    (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube)
    (hc : cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep c ≠
      auxiliaryReference S c) :
    ∃ B : AuxiliaryLiftFirstBaseComponent X, keep B ∧
      cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects
        (fun D => D = B) c =
      cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  have ht : ∃ d ∈ cylLiftFirstInterfaceRetainedOuterDefects H F keep,
      axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.support := by
    by_contra hn
    exact hc (combineCylAxisDefectFamily_eq_off_support _
      (cylLiftFirstInterfaceRetainedOuterDefects_separated H F keep) c (fun d hd hdC => hn ⟨d, hd, hdC⟩))
  obtain ⟨d, hd, hcd⟩ := ht
  obtain ⟨hdH, hdKeep⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hb⟩ := hdKeep
  let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk
    (cylLiftFirstInterfaceLowerBaseObject H F (Sum.inl ⟨d, hdH⟩))
  have hdB : d ∈ cylLiftFirstInterfaceRetainedOuterDefects H F (fun D => D = B) :=
    Finset.mem_filter.mpr ⟨hdH, hdH, rfl⟩
  refine ⟨B, hb, ?_⟩
  exact (combineCylAxisDefectFamily_eq_on_support _ _ d hdB c hcd).trans
    (combineCylAxisDefectFamily_eq_on_support _ _ d hd c hcd).symm

private theorem auxiliaryLiftFirstRestrictedOutput_owner
    (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube)
    (hc : cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep c ≠
      auxiliaryReference S c) :
    ∃ B : AuxiliaryLiftFirstBaseComponent X, keep B ∧
      cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects
        (fun D => D = B) c =
      cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  by_cases ht : ∃ d ∈ cylLiftFirstInterfaceRetainedInnerDefects H F keep,
      axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.support
  · obtain ⟨d, hd, hcd⟩ := ht
    obtain ⟨hdH, hdKeep⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hb⟩ := hdKeep
    let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject H F (Sum.inr ⟨d, hdH⟩))
    have hdB : d ∈ cylLiftFirstInterfaceRetainedInnerDefects H F (fun D => D = B) :=
      Finset.mem_filter.mpr ⟨hdH, hdH, rfl⟩
    refine ⟨B, hb, ?_⟩
    exact (rebase_on_support _ _ hdB hcd).trans (rebase_on_support _ _ hd hcd).symm
  · have hkeep := rebase_off_support (cylLiftFirstInterfaceRetainedInnerDefects_separated H F keep)
      (cylLiftFirstInterfaceRestrictedIntermediate H F keep) c ht
    obtain ⟨B, hb, hB⟩ := auxiliaryLiftFirstRestrictedIntermediate_owner X keep c (hkeep ▸ hc)
    have htB : ¬ ∃ d ∈ cylLiftFirstInterfaceRetainedInnerDefects H F (fun D => D = B),
        axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.support := by
      rintro ⟨d, hd, hcd⟩
      obtain ⟨hdH, hmem, heq⟩ := Finset.mem_filter.mp hd
      exact ht ⟨d, Finset.mem_filter.mpr ⟨hdH, hmem, heq ▸ hb⟩, hcd⟩
    have hiso := rebase_off_support (cylLiftFirstInterfaceRetainedInnerDefects_separated H F (fun D => D = B))
      (cylLiftFirstInterfaceRestrictedIntermediate H F (fun D => D = B)) c htB
    exact ⟨B, hb, hiso.trans (hB.trans hkeep.symm)⟩

/-- Every changed spin of a restricted auxiliary interface already occurs in the interface
reconstructed from one retained base component on the same matching cylinder. -/
theorem auxiliaryLiftFirstRestrictedInterface_owner
    (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube)
    (hc : cylLiftFirstInterfaceRestrictedInterface X.history keep c ≠ auxiliaryReference S c) :
    ∃ B : AuxiliaryLiftFirstBaseComponent X, keep B ∧
      cylLiftFirstInterfaceRestrictedInterface X.history (fun D => D = B) c =
        cylLiftFirstInterfaceRestrictedInterface X.history keep c := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  by_cases ht : ∃ d ∈ cylLiftFirstInterfaceRetainedVerticalDefects X.history keep,
      axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support
  · obtain ⟨d, hd, hcd⟩ := ht
    obtain ⟨hdF, hdKeep⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hb⟩ := hdKeep
    let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk (Sum.inr ⟨d, hdF⟩)
    have hdB : d ∈ cylLiftFirstInterfaceRetainedVerticalDefects X.history (fun D => D = B) :=
      Finset.mem_filter.mpr ⟨hdF, hdF, rfl⟩
    refine ⟨B, hb, ?_⟩
    exact (rebase_on_support _ _ hdB hcd).trans (rebase_on_support _ _ hd hcd).symm
  · have hkeep := rebase_off_support (cylLiftFirstInterfaceRetainedVerticalDefects_separated X.history keep)
      (cylLiftFirstInterfaceRestrictedOutput H F keep) c ht
    obtain ⟨B, hb, hB⟩ := auxiliaryLiftFirstRestrictedOutput_owner X keep c (hkeep ▸ hc)
    have htB : ¬ ∃ d ∈ cylLiftFirstInterfaceRetainedVerticalDefects X.history (fun D => D = B),
        axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support := by
      rintro ⟨d, hd, hcd⟩
      obtain ⟨hdF, hmem, heq⟩ := Finset.mem_filter.mp hd
      exact ht ⟨d, Finset.mem_filter.mpr ⟨hdF, hmem, heq ▸ hb⟩, hcd⟩
    have hiso := rebase_off_support
      (cylLiftFirstInterfaceRetainedVerticalDefects_separated X.history (fun D => D = B))
      (cylLiftFirstInterfaceRestrictedOutput H F (fun D => D = B)) c htB
    exact ⟨B, hb, hiso.trans (hB.trans hkeep.symm)⟩

private theorem rebase_to_same_reference
    {F : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F) :
    rebaseCylAxisDefectPatch F hF τ = combineCylAxisDefectFamily P i τ F hF := by
  funext c
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · rw [rebaseCylAxisDefectPatch, ite_eq_left h]
  · rw [rebase_off_support hF τ c h, combineCylAxisDefectFamily_eq_off_support F hF c (fun d hd hdC => h ⟨d, hd, hdC⟩)]

/-- Retaining all base components reconstructs all three actual auxiliary stages. -/
theorem auxiliaryLiftFirstRestrictedStages_all :
    cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects
        (fun _ => True) = X.history.lower.intermediate ∧
      cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects
        (fun _ => True) = X.history.lower.finalSurface ∧
      cylLiftFirstInterfaceRestrictedInterface X.history (fun _ => True) = X.history.interface := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  have hOuter : cylLiftFirstInterfaceRetainedOuterDefects H F (fun _ => True) = H.outerDefects := by
    ext d
    simp [cylLiftFirstInterfaceRetainedOuterDefects]
  have hInner : cylLiftFirstInterfaceRetainedInnerDefects H F (fun _ => True) = H.innerDefects := by
    ext d
    simp [cylLiftFirstInterfaceRetainedInnerDefects]
  have hVertical : cylLiftFirstInterfaceRetainedVerticalDefects X.history (fun _ => True) = F := by
    ext d
    simp [cylLiftFirstInterfaceRetainedVerticalDefects, F]
  have hIntermediate : cylLiftFirstInterfaceRestrictedIntermediate H F (fun _ => True) = H.intermediate := by
    unfold cylLiftFirstInterfaceRestrictedIntermediate
    rw [H.intermediateIsPatch]
    congr 1
  have hOutput : cylLiftFirstInterfaceRestrictedOutput H F (fun _ => True) = H.finalSurface := by
    unfold cylLiftFirstInterfaceRestrictedOutput
    rw [hIntermediate, rebase_to_same_reference, H.finalIsPatch]
    congr 1
  refine ⟨hIntermediate, hOutput, ?_⟩
  unfold cylLiftFirstInterfaceRestrictedInterface
  change rebaseCylAxisDefectPatch _ _ (cylLiftFirstInterfaceRestrictedOutput H F (fun _ => True)) = _
  rw [hOutput, rebase_to_same_reference, X.history.interfaceIsPatch]
  congr 1

/-- Retaining all base components reconstructs the actual auxiliary interface. -/
theorem auxiliaryLiftFirstRestrictedInterface_all :
    cylLiftFirstInterfaceRestrictedInterface X.history (fun _ => True) = X.history.interface :=
  (auxiliaryLiftFirstRestrictedStages_all X).2.2

/-- A reference face whose projection meets a changed cube in the restricted auxiliary
interface belongs to the expanded footprint of a retained component. -/
theorem auxiliaryLiftFirstRestrictedInterface_changedCube_mem_footprint
    (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube)
    (hc : cylLiftFirstInterfaceRestrictedInterface X.history keep c ≠ auxiliaryReference S c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    ∃ B : AuxiliaryLiftFirstBaseComponent X, keep B ∧
      q ∈ cylLiftFirstInterfaceExpandedFootprint X.history B := by
  obtain ⟨B, hB, hiso⟩ := auxiliaryLiftFirstRestrictedInterface_owner X keep c hc
  refine ⟨B, hB, ?_⟩
  refine ⟨hq, v, hvq, Or.inr ⟨c, ?_, hvc⟩⟩
  exact fun h => hc (hiso.symm.trans h)

/-- At each actual auxiliary stage, every reference tile meeting the projection
of a changed cube belongs to the expanded footprint of some base component. -/
theorem auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨
      σ = X.history.interface)
    (c : Cube) (hc : σ c ≠ auxiliaryReference S c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    ∃ B : AuxiliaryLiftFirstBaseComponent X,
      q ∈ cylLiftFirstInterfaceExpandedFootprint X.history B := by
  obtain ⟨hI, hF, hX⟩ := auxiliaryLiftFirstRestrictedStages_all X
  rcases hσ with rfl | rfl | rfl
  · rw [← hI] at hc
    obtain ⟨B, _, hB⟩ := auxiliaryLiftFirstRestrictedIntermediate_owner X (fun _ => True) c hc
    refine ⟨B, ?_⟩
    exact ⟨hq, v, hvq, Or.inl (Or.inl (Or.inr ⟨c, fun h => hc (hB.symm.trans h), hvc⟩))⟩
  · rw [← hF] at hc
    obtain ⟨B, _, hB⟩ := auxiliaryLiftFirstRestrictedOutput_owner X (fun _ => True) c hc
    refine ⟨B, ?_⟩
    exact ⟨hq, v, hvq, Or.inl (Or.inr ⟨c, fun h => hc (hB.symm.trans h), hvc⟩)⟩
  · rw [← hX] at hc
    obtain ⟨B, _, hB⟩ :=
      auxiliaryLiftFirstRestrictedInterface_changedCube_mem_footprint X (fun _ => True) c hc hq hvq hvc
    exact ⟨B, hB⟩

/-- Retaining no base components gives the reference surface. -/
theorem auxiliaryLiftFirstRestrictedInterface_none :
    cylLiftFirstInterfaceRestrictedInterface X.history (fun _ => False) = auxiliaryReference S := by
  funext c
  simp [cylLiftFirstInterfaceRestrictedInterface, cylLiftFirstInterfaceRestrictedOutput,
    cylLiftFirstInterfaceRestrictedIntermediate, cylLiftFirstInterfaceRetainedVerticalDefects,
    cylLiftFirstInterfaceRetainedInnerDefects, cylLiftFirstInterfaceRetainedOuterDefects,
    rebaseCylAxisDefectPatch, combineCylAxisDefectFamily]

end
end TiltedIsing.Impl.Interface
