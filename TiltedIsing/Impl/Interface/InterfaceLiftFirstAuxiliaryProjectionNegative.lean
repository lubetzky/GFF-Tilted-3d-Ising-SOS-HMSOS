-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryIsolatedBlocks
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryWindows
public import TiltedIsing.Impl.Interface.ProjectionNegativeFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Removed faces and new projection orbits of revised base components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "R" => auxiliaryReference S

/-- The assigned reference faces of all revised base components
on the common lift, before the projected-change closure. -/
def auxiliaryLiftFirstRawFaces : Set OrientedReferenceFace :=
  ⋃ B : (cylLiftFirstInterfaceBaseOverlapGraph H F).ConnectedComponent,
    (cylLiftFirstInterfaceBaseFootprintComponents H F B).1

private theorem auxiliaryLiftFirst_assignedFace_mem_raw (d : CylLiftFirstInterfaceBaseObject H F)
    (q : OrientedReferenceFace) (hq : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F d) :
    q ∈ auxiliaryLiftFirstRawFaces X :=
  Set.mem_iUnion.mpr ⟨(cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk d,
    Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩⟩

private theorem auxiliaryLiftFirst_lowerAssignedFace_mem_raw (d : CylHistoryDefect H)
    (q : OrientedReferenceFace) (hq : q ∈ cylLiftFirstHistoryAssignedFootprint H d) :
    q ∈ auxiliaryLiftFirstRawFaces X :=
  auxiliaryLiftFirst_assignedFace_mem_raw X (cylLiftFirstInterfaceLowerBaseObject H F d) q
    (Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩)

/-- Every oriented reference face removed at any of the three inverse
steps belongs to the original assigned masks before expansion. -/
theorem auxiliaryLiftFirst_removedFaces_subset_raw :
    orientedReferenceFaces R \ orientedReferenceFaces (H).intermediate ⊆ auxiliaryLiftFirstRawFaces X ∧
    orientedReferenceFaces R \ orientedReferenceFaces (H).finalSurface ⊆ auxiliaryLiftFirstRawFaces X ∧
    orientedReferenceFaces R \ orientedReferenceFaces X.history.interface ⊆ auxiliaryLiftFirstRawFaces X := by
  have first : orientedReferenceFaces R \ orientedReferenceFaces (H).intermediate ⊆
      auxiliaryLiftFirstRawFaces X := by
    intro q hq
    rw [(H).intermediateIsPatch] at hq
    obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face _ _ q hq
    exact auxiliaryLiftFirst_lowerAssignedFace_mem_raw X (.inl ⟨d, hd⟩) q
      (cylLiftFirstDefectRemovedFaces_subset d hr)
  have second : orientedReferenceFaces R \ orientedReferenceFaces (H).finalSurface ⊆
      auxiliaryLiftFirstRawFaces X := by
    intro q hq
    by_cases hH : q ∈ orientedReferenceFaces (H).intermediate
    · have hx : q ∈ orientedReferenceFaces (H).intermediate \ orientedReferenceFaces
          (combineCylAxisDefectFamily (auxiliaryPeriodMap S) 1 (H).intermediate (H).innerDefects (H).innerSeparated) := by
        rw [← (H).finalIsPatch]
        exact ⟨hH, hq.2⟩
      obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face _ _ q hx
      exact auxiliaryLiftFirst_lowerAssignedFace_mem_raw X (.inr ⟨d, hd⟩) q
        (Set.mem_iUnion₂.mpr ⟨q, cylLiftFirstDefectRemovedFaces_subset d hr, Or.inl ⟨rfl, hH, hq.1⟩⟩)
    · exact first ⟨hq.1, hH⟩
  refine ⟨first, second, ?_⟩
  intro q hq
  by_cases hF : q ∈ orientedReferenceFaces (H).finalSurface
  · have hx : q ∈ orientedReferenceFaces (H).finalSurface \ orientedReferenceFaces
        (combineCylAxisDefectFamily (auxiliaryPeriodMap S) 2 (H).finalSurface F X.history.verticalSeparated) := by
      rw [← X.history.interfaceIsPatch]
      exact ⟨hF, hq.2⟩
    obtain ⟨d, hd, hr⟩ := combineCylAxisDefectFamily_removed_face _ _ q hx
    obtain ⟨z, hz, hmask⟩ := Set.mem_iUnion₂.mp (cylLiftFirstDefectRemovedFaces_subset d hr)
    exact auxiliaryLiftFirst_assignedFace_mem_raw X (.inr ⟨d, hd⟩) q
      (Set.mem_iUnion₂.mpr ⟨z, hz, hq.1, hmask.2⟩)
  · exact second ⟨hq.1, hF⟩

private theorem liftFirstProjectedChanges_subset_negativeFaces_of_removed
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
theorem auxiliaryLiftFirst_projectedChanges_subset_negativeFaces :
    ∀ σ ∈ ({X.history.lower.intermediate, X.history.lower.finalSurface, X.history.interface} :
        Set (Cube → Bool)),
      projectCubeSet {c | σ c ≠ R c} \
          projectedFootprintTriangleSupport (auxiliaryLiftFirstRawFaces X) ⊆
        {v | ∃ e ∈ interfaceNegativeFaces σ, v ∈ projectedPlaquetteTriangles e} := by
  intro σ hσ
  have h := auxiliaryLiftFirst_removedFaces_subset_raw X
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl
  · exact liftFirstProjectedChanges_subset_negativeFaces_of_removed _ _ h.1
  · exact liftFirstProjectedChanges_subset_negativeFaces_of_removed _ _ h.2.1
  · exact liftFirstProjectedChanges_subset_negativeFaces_of_removed _ _ h.2.2

/-- For an actual isolated base component, every changed triangle outside its
old footprint comes from a negative face of the same isolated stage. These are
the three configurations used in the expanded footprint (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem auxiliaryLiftFirst_isolatedProjectedChanges_subset_negativeFaces
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : (cylLiftFirstInterfaceBaseOverlapGraph H F).ConnectedComponent) :
    let keep := fun D => D = B
    ∀ σ ∈ ({cylLiftFirstInterfaceRestrictedIntermediate H F keep,
      cylLiftFirstInterfaceRestrictedOutput H F keep, cylLiftFirstInterfaceRestrictedInterface X.history keep} :
      Set (Cube → Bool)),
      projectCubeSet {c | σ c ≠ R c} \
          projectedFootprintTriangleSupport (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 ⊆
        {v | ∃ e ∈ interfaceNegativeFaces σ, v ∈ projectedPlaquetteTriangles e} := by
  intro keep σ hσ
  let Y := auxiliaryLiftFirstRestrictedHistory X keep hS
  let e := auxiliaryLiftFirstRestrictedBaseComponentEquiv X keep hS
  have hComponent (D : AuxiliaryLiftFirstBaseComponent Y) :
      (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower Y.history.verticalDefects D).1 =
        (cylLiftFirstInterfaceBaseFootprintComponents H F (e D).val).1 :=
    auxiliaryLiftFirstRestrictedBaseComponent_oldFootprint X keep hS D
  have hOld : auxiliaryLiftFirstRawFaces Y =
      (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 := by
    ext q
    simp only [auxiliaryLiftFirstRawFaces, Set.mem_iUnion]
    constructor
    · rintro ⟨D, hD⟩
      have he : (e D).val = B := (e D).property
      rwa [hComponent, he] at hD
    · intro hq
      let d : {D : (cylLiftFirstInterfaceBaseOverlapGraph H F).ConnectedComponent // keep D} :=
        ⟨B, rfl⟩
      refine ⟨e.symm d, ?_⟩
      rw [hComponent, show e (e.symm d) = d from
        e.apply_symm_apply d]
      exact hq
  have hp := auxiliaryLiftFirst_projectedChanges_subset_negativeFaces Y σ hσ
  rwa [hOld] at hp

end
end TiltedIsing.Impl.Interface
