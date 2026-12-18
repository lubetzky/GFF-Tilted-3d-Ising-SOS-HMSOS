-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Interface.ProjectionNegativeFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionBase

/-! # Projected auxiliary changes outside the old footprint -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "R" => auxiliaryReference S

/-- The old reference faces of all base components of an auxiliary history
on the common lift, before the projected-change closure. -/
def auxiliaryHistoryOldFaces : Set OrientedReferenceFace :=
  ⋃ B : (cylInterfaceBaseOverlapGraph H F).ConnectedComponent,
    (cylInterfaceBaseFootprintComponents H F B).1

private theorem auxiliaryHistory_assignedFace_mem_old (d : CylInterfaceBaseObject H F)
    (q : OrientedReferenceFace) (hq : q ∈ cylInterfaceBaseAssignedFootprint H F d) :
    q ∈ auxiliaryHistoryOldFaces X :=
  Set.mem_iUnion.mpr ⟨(cylInterfaceBaseOverlapGraph H F).connectedComponentMk d,
    Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩⟩

private theorem auxiliaryHistory_lowerAssignedFace_mem_old (d : CylHistoryDefect H)
    (q : OrientedReferenceFace) (hq : q ∈ cylHistoryAssignedFootprint H d) :
    q ∈ auxiliaryHistoryOldFaces X :=
  auxiliaryHistory_assignedFace_mem_old X (cylInterfaceLowerBaseObject H F d) q
    (Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩)

/-- The actual old auxiliary footprints contain all reference faces removed at
any of the three inverse stages (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryHistory_removedFaces_subset_old :
    orientedReferenceFaces R \ orientedReferenceFaces X.history.lower.intermediate ⊆
        auxiliaryHistoryOldFaces X ∧
      orientedReferenceFaces R \ orientedReferenceFaces X.history.lower.finalSurface ⊆
        auxiliaryHistoryOldFaces X ∧
      orientedReferenceFaces R \ orientedReferenceFaces X.history.interface ⊆
        auxiliaryHistoryOldFaces X := by
  have hlower : orientedReferenceFaces R \ orientedReferenceFaces X.history.lower.finalSurface ⊆
      auxiliaryHistoryOldFaces X := by
    intro q hq
    obtain ⟨d, hd⟩ := cylHistory_removed_face_mem_assigned H q hq
    exact auxiliaryHistory_lowerAssignedFace_mem_old X d q hd
  refine ⟨?_, hlower, ?_⟩
  · intro q hq
    rw [X.history.lower.intermediateIsPatch] at hq
    obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face _ _ q hq
    exact auxiliaryHistory_lowerAssignedFace_mem_old X (Sum.inl ⟨d, hd⟩) q
      (cylAxisDefectRemovedFaces_subset d hr)
  · intro q hq
    by_cases h : q ∈ orientedReferenceFaces X.history.lower.finalSurface
    · have hr : q ∈ orientedReferenceFaces X.history.lower.finalSurface \
          orientedReferenceFaces (combineCylAxisDefectFamily (auxiliaryPeriodMap S) 2
            X.history.lower.finalSurface F X.history.verticalSeparated) := by
        rw [← X.history.interfaceIsPatch]
        exact ⟨h, hq.2⟩
      obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face _ _ q hr
      have hc := cylAxisDefectRemovedFaces_subset d hr
      exact auxiliaryHistory_assignedFace_mem_old X (Sum.inr ⟨d, hd⟩) q
        ⟨hq.1, hc.2.1, hc.2.2⟩
    · exact hlower ⟨hq.1, h⟩

private theorem auxiliaryProjectedChanges_subset_negativeFaces_of_removed
    (σ : Cube → Bool) (Q : Set OrientedReferenceFace)
    (hQ : orientedReferenceFaces R \ orientedReferenceFaces σ ⊆ Q) :
    projectCubeSet {c | σ c ≠ R c} \ projectedFootprintTriangleSupport Q ⊆
      {v | ∃ e ∈ interfaceNegativeFaces σ, v ∈ projectedPlaquetteTriangles e} := by
  intro v hv
  obtain ⟨q, hq, htile⟩ := auxiliaryReference_covers_triangle S v
  obtain ⟨htag, hsurf⟩ := orientedReferenceFace_positive_of_monotone R
    (auxiliaryReference_isMonotone S) q hq
  have hshared : q ∈ orientedReferenceFaces σ := by
    by_contra h
    apply hv.2
    exact ⟨q, hQ ⟨hq, h⟩, by simpa [projectedPlaquetteTriangles] using htile⟩
  have hσ₀ : σ q.1.1 = true := hshared.2.trans htag
  have hσ₁ : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = false := by
    have he := hshared.1
    change σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) at he
    cases h : σ (q.1.1 + TiltedIsing.unitVec q.1.2) with
    | false => rfl
    | true => exact (he (hσ₀.trans h.symm)).elim
  exact diagonalLine_negativeFace_of_sharedFace σ R (matchingSurface_monotone S.planeMatching)
    v q.1 htile hsurf hσ₀ hσ₁ hv.1

/-- Each projected change outside the actual old footprint lies on a negative
face of its own stage. The triangle cover is read from the auxiliary matching
itself, so the local implication also holds when a direction is inactive
(the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryHistory_projectedChanges_subset_negativeFaces :
    ∀ σ ∈ ({X.history.lower.intermediate, X.history.lower.finalSurface, X.history.interface} :
        Set (Cube → Bool)),
      projectCubeSet {c | σ c ≠ R c} \
          projectedFootprintTriangleSupport (auxiliaryHistoryOldFaces X) ⊆
        {v | ∃ e ∈ interfaceNegativeFaces σ, v ∈ projectedPlaquetteTriangles e} := by
  intro σ hσ
  have h := auxiliaryHistory_removedFaces_subset_old X
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl
  · exact auxiliaryProjectedChanges_subset_negativeFaces_of_removed _ _ h.1
  · exact auxiliaryProjectedChanges_subset_negativeFaces_of_removed _ _ h.2.1
  · exact auxiliaryProjectedChanges_subset_negativeFaces_of_removed _ _ h.2.2

/-- For an actual isolated base component, every changed triangle outside its
old footprint comes from a negative face of the same isolated stage. These are
the three configurations used in the expanded footprint (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem auxiliaryHistory_isolatedProjectedChanges_subset_negativeFaces
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : (cylInterfaceBaseOverlapGraph H F).ConnectedComponent) :
    let keep := fun D => D = B
    ∀ σ ∈ ({cylInterfaceRestrictedIntermediate H F keep,
      cylInterfaceRestrictedOutput H F keep, cylInterfaceRestrictedInterface X.history keep} :
      Set (Cube → Bool)),
      projectCubeSet {c | σ c ≠ R c} \
          projectedFootprintTriangleSupport (cylInterfaceBaseFootprintComponents H F B).1 ⊆
        {v | ∃ e ∈ interfaceNegativeFaces σ, v ∈ projectedPlaquetteTriangles e} := by
  intro keep σ hσ
  let Y := auxiliaryRestrictedHistory X keep hS
  let e := auxiliaryRestrictedBaseComponentEquiv X keep hS
  have hComponent (D : AuxiliaryHistoryBaseComponent Y) :
      (cylInterfaceBaseFootprintComponents Y.history.lower Y.history.verticalDefects D).1 =
        (cylInterfaceBaseFootprintComponents H F (e D).val).1 :=
    auxiliaryRestrictedBaseComponent_oldFootprint X keep hS D
  have hOld : auxiliaryHistoryOldFaces Y =
      (cylInterfaceBaseFootprintComponents H F B).1 := by
    ext q
    simp only [auxiliaryHistoryOldFaces, Set.mem_iUnion]
    constructor
    · rintro ⟨D, hD⟩
      have he : (e D).val = B := (e D).property
      rwa [hComponent, he] at hD
    · intro hq
      let d : {D : (cylInterfaceBaseOverlapGraph H F).ConnectedComponent // keep D} :=
        ⟨B, rfl⟩
      refine ⟨e.symm d, ?_⟩
      rw [hComponent, show e (e.symm d) = d from
        e.apply_symm_apply d]
      exact hq
  have hp := auxiliaryHistory_projectedChanges_subset_negativeFaces Y σ hσ
  rwa [hOld] at hp

end
end TiltedIsing.Impl.Interface
