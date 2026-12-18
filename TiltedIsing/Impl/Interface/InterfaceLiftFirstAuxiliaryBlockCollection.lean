-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryIsolatedBlocks
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryColumnOwner
import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # The horizontal reference face of a revised auxiliary history block -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem cylAxisDefect_exists_changed_cube {Λ : Type} [AddCommGroup Λ]
    {P : Λ →+ Cube} {i : Fin 3} {σ : Cube → Bool}
    (d : CylAxisDefect P i σ) (hd : d.support.Nonempty) :
    ∃ c, d.configuration c ≠ σ c := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hx : x ∈ cylAxisSupportLift P i d.support := hv
  rw [← d.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hx
  obtain ⟨c, hc, -⟩ := hx
  exact ⟨c, hc⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

private theorem auxiliaryLowerDefect_changes_column (d : CylHistoryDefect X.history.lower) :
    ∃ z : Square, cylHistoryDefectChangesColumn X.history.lower z d := by
  rcases d with a | b
  · obtain ⟨⟨x, y, z⟩, h⟩ := cylAxisDefect_exists_changed_cube a.val
      (X.history.lower.outerSupportsNonempty a.val a.property)
    exact ⟨(x, y), z, h⟩
  · obtain ⟨⟨x, y, z⟩, h⟩ := cylAxisDefect_exists_changed_cube b.val
      (X.history.lower.innerSupportsNonempty b.val b.property)
    exact ⟨(x, y), z, h⟩

/-- Every actual base object's old footprint on a vertically active sector
contains a horizontal reference face (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], inactive-stage
consistency). This applies even if lower displacements cancel across stages. -/
theorem auxiliaryLiftFirstBaseObject_contains_horizontalDot
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (b : CylLiftFirstInterfaceBaseObject X.history.lower X.history.verticalDefects) :
    ∃ z : Square, columnReferenceFace (auxiliaryReference S) z ∈
      cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects b := by
  let h := X.history.lower
  let σ := auxiliaryReference S
  have hg := graphConfiguration_of_verticalAntitone σ
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  rcases b with C | d
  · obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨z, hz⟩ := auxiliaryLowerDefect_changes_column X a
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨a, ha,
      cylLiftFirstHistoryDefectChangesColumn_face_mem h hg z a hz⟩⟩
  · obtain ⟨v, hv⟩ := X.history.verticalNonempty d.val d.property
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hz : z ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support := hv
    have hn := mem_nbhd2_of_sqStarDist_le hz (show sqStarDist z z ≤ 2 by rw [sqStarDist_eq_supDist]; simp)
    exact ⟨z, (cylLiftFirst_dot_mem_iff (auxiliaryPeriodMap S) 2 σ d.val.support _ true).mpr
      ⟨columnReferenceFace_mem σ hg z, hn, by
        simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hn⟩⟩

/-- Every expanded component, and hence every nonempty regrouped history
block, retains a horizontal reference face on the matching cylinder.
This is the footprint witness needed for transport across the no-vertical
sector convention. -/
theorem auxiliaryLiftFirstExpandedFootprint_contains_horizontalDot
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryLiftFirstBaseComponent X) :
    ∃ z : Square, cylOrientedFace (auxiliaryPeriodMap S)
      (columnReferenceFace (auxiliaryReference S) z) ∈ auxiliaryLiftFirstExpandedFootprint X B := by
  obtain ⟨b, hb⟩ := B.nonempty_supp
  obtain ⟨z, hz⟩ := auxiliaryLiftFirstBaseObject_contains_horizontalDot X hS b
  let q := columnReferenceFace (auxiliaryReference S) z
  refine ⟨z, ?_⟩
  rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
  refine ⟨q, ?_, rfl⟩
  let v := (plaquetteEdge q.1.1 q.1.2).1
  have href := columnReferenceFace_mem (auxiliaryReference S)
    (graphConfiguration_of_verticalAntitone _ (auxiliaryReference_hasFiberEnds S 2 hS.ne')
      (auxiliaryReference_isMonotone S).2.2) z
  exact ⟨href, v, by simp [v, projectedPlaquetteTriangles],
    Or.inl (Or.inl (Or.inl ⟨q, Set.mem_iUnion₂.mpr ⟨b, hb, hz⟩, Or.inl rfl⟩))⟩

section Collection

variable {S : InterfaceMatchingSector}
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

/-- Nonempty expanded blocks have distinct isolated histories. -/
theorem auxiliaryLiftFirstIsolatedBlock_injective (X : AuxiliaryInterfaceHistory S) :
    Function.Injective (auxiliaryLiftFirstIsolatedBlock X hS) := by
  intro A B he
  by_contra hne
  have hAB : A.val ≠ B.val := fun h => hne (Subtype.ext h)
  have hp := auxiliaryLiftFirstExpandedComponents_isOverlapPartition X
  obtain ⟨C, hCA⟩ := (hp.2.1 A.val A.2).1
  obtain ⟨z, hz⟩ := auxiliaryLiftFirstExpandedFootprint_contains_horizontalDot X hS C
  have hzA := Finset.mem_biUnion.mpr ⟨C, hCA, hz⟩
  rw [← auxiliaryLiftFirstIsolatedBlock_window X hS A, he,
    auxiliaryLiftFirstIsolatedBlock_window X hS B] at hzA
  obtain ⟨D, hDB, hzB⟩ := Finset.mem_biUnion.mp hzA
  exact Finset.disjoint_left.mp ((hp.2.2 A.2 B.2 hAB C hCA D hDB).2) hz hzB

/-- The finite collection of normalized histories carried by an auxiliary history. -/
def auxiliaryLiftFirstNormalizedBlocks (X : AuxiliaryInterfaceHistory S) :
    Finset (AuxiliaryLiftFirstNormalizedBlock S) :=
  (auxiliaryLiftFirstExpandedComponents X).attach.image (auxiliaryLiftFirstIsolatedBlock X hS)

theorem mem_auxiliaryLiftFirstNormalizedBlocks_iff (X : AuxiliaryInterfaceHistory S)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    B ∈ auxiliaryLiftFirstNormalizedBlocks hS X ↔ ∃ K, auxiliaryLiftFirstIsolatedBlock X hS K = B := by
  simp [auxiliaryLiftFirstNormalizedBlocks]

/-- The history's expanded window is the union of its normalized blocks' windows. -/
theorem auxiliaryLiftFirstNormalizedBlocks_window (X : AuxiliaryInterfaceHistory S) :
    (auxiliaryLiftFirstNormalizedBlocks hS X).biUnion
        (fun B => auxiliaryLiftFirstExpandedFaces B.val) = auxiliaryLiftFirstExpandedFaces X := by
  have hcover := (auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).1
  ext q
  constructor
  · intro hq
    obtain ⟨B, hB, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨K, rfl⟩ := (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X B).mp hB
    rw [auxiliaryLiftFirstIsolatedBlock_window] at hq
    obtain ⟨C, _, hc⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hc⟩
  · intro hq
    obtain ⟨C, hc, hq⟩ := Finset.mem_biUnion.mp hq
    rw [← hcover] at hc
    obtain ⟨K, hK, hCK⟩ := Finset.mem_biUnion.mp hc
    let B := auxiliaryLiftFirstIsolatedBlock X hS ⟨K, hK⟩
    refine Finset.mem_biUnion.mpr ⟨B, (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X B).mpr ⟨_, rfl⟩, ?_⟩
    change q ∈ auxiliaryLiftFirstExpandedFaces (auxiliaryLiftFirstIsolatedBlock X hS ⟨K, hK⟩).val
    rw [auxiliaryLiftFirstIsolatedBlock_window]
    exact Finset.mem_biUnion.mpr ⟨C, hCK, hq⟩

/-- The normalized blocks of a history are compatible in expanded reference footprints. -/
theorem auxiliaryLiftFirstNormalizedBlocks_pairwise (X : AuxiliaryInterfaceHistory S) :
    (↑(auxiliaryLiftFirstNormalizedBlocks hS X) : Set (AuxiliaryLiftFirstNormalizedBlock S)).Pairwise
      (fun A B => Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces B.val)) := by
  intro A hA B hB hne
  obtain ⟨K, rfl⟩ := (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X A).mp hA
  obtain ⟨L, rfl⟩ := (mem_auxiliaryLiftFirstNormalizedBlocks_iff hS X B).mp hB
  rw [auxiliaryLiftFirstIsolatedBlock_window, auxiliaryLiftFirstIsolatedBlock_window]
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨C, hCK, hqC⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨D, hDL, hqD⟩ := Finset.mem_biUnion.mp hq'
  have hKL : K.val ≠ L.val := fun he => hne (congrArg _ (Subtype.ext he))
  exact Finset.disjoint_left.mp
    ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.2 K.2 L.2 hKL C hCK D hDL).2 hqC hqD

end Collection

end
end TiltedIsing.Impl.Interface
