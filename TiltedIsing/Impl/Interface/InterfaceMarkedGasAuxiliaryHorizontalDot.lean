-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # The horizontal reference face of an actual auxiliary history block -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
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
theorem auxiliaryBaseObject_contains_horizontalDot
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (b : CylInterfaceBaseObject X.history.lower X.history.verticalDefects) :
    ∃ z : Square, columnReferenceFace (auxiliaryReference S) z ∈
      cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects b := by
  let h := X.history.lower
  let σ := auxiliaryReference S
  have hg := graphConfiguration_of_verticalAntitone σ
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  rcases b with C | d
  · obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨z, hz⟩ := auxiliaryLowerDefect_changes_column X a
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨a, ha,
      cylHistoryDefectChangesColumn_face_mem h hg z a hz⟩⟩
  · obtain ⟨v, hv⟩ := X.history.verticalNonempty d.val d.property
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hz : z ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support := hv
    have hn := mem_nbhd2_of_sqStarDist_le hz (show sqStarDist z z ≤ 2 by rw [sqStarDist_eq_supDist]; simp)
    exact ⟨z, ⟨columnReferenceFace_mem σ hg z, hn, by
      simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hn⟩⟩

/-- Every expanded component, and hence every nonempty regrouped history
block, retains a horizontal reference face on the matching cylinder.
This is the footprint witness needed for transport across the no-vertical
sector convention. -/
theorem auxiliaryHistoryExpandedFootprint_contains_horizontalDot
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryHistoryBaseComponent X) :
    ∃ z : Square, cylOrientedFace (auxiliaryPeriodMap S)
      (columnReferenceFace (auxiliaryReference S) z) ∈ auxiliaryHistoryExpandedFootprint X B := by
  obtain ⟨b, hb⟩ := B.nonempty_supp
  obtain ⟨z, hz⟩ := auxiliaryBaseObject_contains_horizontalDot X hS b
  refine ⟨z, auxiliaryHistoryExpandedFootprint_contains_old X _ ⟨_, ?_, rfl⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hz⟩

end
end TiltedIsing.Impl.Interface
