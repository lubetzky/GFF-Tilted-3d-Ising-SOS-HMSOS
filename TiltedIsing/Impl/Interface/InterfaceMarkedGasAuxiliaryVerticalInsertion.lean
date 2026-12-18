-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOuterInsertion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
public import TiltedIsing.Impl.Interface.ColumnDisplacement
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Lower-stage independence near a foreign vertical state

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. If a lower state alters a physical
column in another history's vertical collar, the two histories share
that column's original reference dot.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects

/-- A face assigned to an actual base object belongs to the expanded window. -/
theorem auxiliaryBaseFace_mem_expandedFaces
    (o : CylInterfaceBaseObject H F) {q : OrientedReferenceFace}
    (hq : q ∈ cylInterfaceBaseAssignedFootprint H F o) :
    cylOrientedFace Pₛ q ∈ auxiliaryHistoryExpandedFaces X := by
  let B := (cylInterfaceBaseOverlapGraph H F).connectedComponentMk o
  exact Finset.mem_biUnion.mpr
    ⟨B, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old X B
      ⟨q, Set.mem_iUnion₂.mpr
         ⟨o, (SimpleGraph.ConnectedComponent.mem_supp_iff B o).mpr rfl, hq⟩, rfl⟩⟩

include hS in
private theorem auxiliaryLowerColumn_dot_mem_of_defectChange (z : Square) (d : CylHistoryDefect H)
    (hd : cylHistoryDefectChangesColumn H z d) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryHistoryExpandedFaces X := by
  have hg := isGraphConfiguration_of_antitone2_ends (auxiliaryReference_isMonotone S).2.2
    (auxiliaryReference_hasVerticalEnds S hS)
  exact auxiliaryBaseFace_mem_expandedFaces X (cylInterfaceLowerBaseObject H F d)
    (cylHistoryAssignedFootprint_subset_component H d
      (cylHistoryDefectChangesColumn_face_mem H hg z d hd))

include hS in
/-- An actual lower configuration changing a cube puts its column's reference dot
in the expanded window of the history, including when both lower stages are active. -/
theorem auxiliaryLowerColumn_dot_mem_of_change (z : Square) (k : ℤ)
    (hd : (H).intermediate (z.1, z.2, k) ≠ ref (z.1, z.2, k) ∨
      (H).finalSurface (z.1, z.2, k) ≠ ref (z.1, z.2, k)) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryHistoryExpandedFaces X := by
  by_cases h : (H).intermediate (z.1, z.2, k) = ref (z.1, z.2, k)
  · have hs : (H).finalSurface (z.1, z.2, k) ≠ (H).intermediate (z.1, z.2, k) := by
      rw [h]
      exact hd.resolve_left (fun hn => hn h)
    rw [(H).finalIsPatch] at hs
    obtain ⟨d, hd, hc⟩ := cyl_patch_changed_spin_member _ (H).innerSeparated _ hs
    exact auxiliaryLowerColumn_dot_mem_of_defectChange X hS z (Sum.inr ⟨d, hd⟩) ⟨k, hc⟩
  · rw [(H).intermediateIsPatch] at h
    obtain ⟨d, hd, hc⟩ := cyl_patch_changed_spin_member _ (H).outerSeparated _ h
    exact auxiliaryLowerColumn_dot_mem_of_defectChange X hS z (Sum.inl ⟨d, hd⟩) ⟨k, hc⟩

include hS in
/-- Every column in an actual vertical state's two-square collar contributes its
original reference dot to the expanded window of the history. -/
theorem auxiliaryVerticalCollar_dot_mem (d : ↥F) (z : Square)
    (hz : z ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryHistoryExpandedFaces X := by
  have hg := isGraphConfiguration_of_antitone2_ends (auxiliaryReference_isMonotone S).2.2
    (auxiliaryReference_hasVerticalEnds S hS)
  exact auxiliaryBaseFace_mem_expandedFaces X (Sum.inr d)
    ⟨columnReferenceFace_mem ref hg z, hz, by
      simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩

include hS in
/-- A history with disjoint expanded footprint leaves both lower configurations
unchanged throughout the collar of a vertical state of the other history. -/
theorem auxiliaryVerticalCollar_foreign_lower_eq (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
    (d : ↥Y.history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) (k : ℤ) :
    (H).intermediate (z.1, z.2, k) = ref (z.1, z.2, k) ∧
      (H).finalSurface (z.1, z.2, k) = ref (z.1, z.2, k) := by
  by_contra! hd
  have hChange : (H).intermediate (z.1, z.2, k) ≠ ref (z.1, z.2, k) ∨
      (H).finalSurface (z.1, z.2, k) ≠ ref (z.1, z.2, k) := by
    by_cases he : (H).intermediate (z.1, z.2, k) = ref (z.1, z.2, k)
    · exact Or.inr (hd he)
    · exact Or.inl he
  exact Finset.disjoint_left.mp h (auxiliaryLowerColumn_dot_mem_of_change X hS z k hChange)
    (auxiliaryVerticalCollar_dot_mem Y hS d z hz)

end
end TiltedIsing.Impl.Interface
