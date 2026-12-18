-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalInsertion
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.IsolatedInnerReference
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood

/-! # Cross-history locality of the intermediate reference

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. In an active inner direction, the
monotone reference dot is read either by the inner state or by an
outer state displacing that dot. Both cases charge the same face.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- The dot of the matching reference in the active second sorting direction. -/
def auxiliaryInnerReferenceDot (S : InterfaceMatchingSector) (v : Square) : OrientedReferenceFace :=
  axisColumnDot 1 v (charge (axisDefectSupport.axisFiber 1 (auxiliaryReference S) v))

private theorem auxiliaryInnerRef_graph (h : N₁ ≠ 0) :
    AxisHeightGraph 1 ref (fun v => charge (axisDefectSupport.axisFiber 1 ref v)) :=
  axisHeightGraph_of_antitone 1 ref (auxiliaryReference_isMonotone S).2.1
    (auxiliaryReference_hasFiberEnds S 1 h)

private theorem auxiliaryInnerIntermediate_graph (h : N₁ ≠ 0) :
    AxisHeightGraph 1 (H).intermediate
      (fun v => charge (axisDefectSupport.axisFiber 1 (H).intermediate v)) :=
  axisHeightGraph_of_antitone 1 (H).intermediate
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos) (X.innerStep.2 h).2.1

private theorem auxiliaryInnerReferenceDot_mem_of_displaced
    (h : N₁ ≠ 0) (v : Square)
    (hd : charge (axisDefectSupport.axisFiber 1 (H).intermediate v) ≠
      charge (axisDefectSupport.axisFiber 1 ref v)) :
    cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v) ∈ auxiliaryHistoryExpandedFaces X := by
  let q := auxiliaryInnerReferenceDot S v
  have hq : q ∈ orientedReferenceFaces ref :=
    (axisColumnDot_mem_iff 1 ref _ (auxiliaryInnerRef_graph h) v _).mpr rfl
  have hno : q ∉ orientedReferenceFaces (H).intermediate := fun hx =>
    hd ((axisColumnDot_mem_iff 1 _ _ (auxiliaryInnerIntermediate_graph X h) v _).mp hx).symm
  rw [(H).intermediateIsPatch] at hno
  obtain ⟨a, ha, hrem⟩ := combineCylAxisDefectFamily_removed_face _ (H).outerSeparated q ⟨hq, hno⟩
  exact auxiliaryOuterFootprint_subset_expandedFaces X ⟨a, ha⟩
    ⟨q, cylAxisDefectRemovedFaces_subset a hrem, rfl⟩

/-- The original second-axis dot lies in the actual expanded window throughout an
inner state's two-square neighborhood. -/
theorem auxiliaryInnerCollar_dot_mem (d : CylHistoryInnerDefect H) (v : Square)
    (hv : v ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v) ∈ auxiliaryHistoryExpandedFaces X := by
  have h : N₁ ≠ 0 := fun hz => by
    have hm : (H).innerDefects.Nonempty := ⟨d.val, d.2⟩
    rw [(auxiliaryHistory_inactiveDefects X).2 hz] at hm
    exact Finset.not_nonempty_empty hm
  let a := fun v => charge (axisDefectSupport.axisFiber 1 (H).intermediate v)
  let b := fun v => charge (axisDefectSupport.axisFiber 1 ref v)
  by_cases he : a v = b v
  · let q := auxiliaryInnerReferenceDot S v
    have hq : axisColumnDot 1 v (a v) = q := congrArg (axisColumnDot 1 v) he
    have hfoot : q ∈ cylHistoryInnerFootprint H d := hq ▸
      axisColumnDot_mem 1 (H).intermediate a (auxiliaryInnerIntermediate_graph X h) _ v hv
    have hcar : q ∈ cylHistoryCarriedFootprint H d := by
      refine Set.mem_iUnion₂.mpr ⟨q, hfoot, Or.inl ⟨rfl, hfoot.1, ?_⟩⟩
      exact (axisColumnDot_mem_iff 1 ref b (auxiliaryInnerRef_graph h) v _).mpr rfl
    let D : CylHistoryDefect H := Sum.inr d
    exact auxiliaryBaseFace_mem_expandedFaces X (cylInterfaceLowerBaseObject H F D)
      (cylHistoryAssignedFootprint_subset_component H D hcar)
  · exact auxiliaryInnerReferenceDot_mem_of_displaced X h v he

/-- A history with disjoint expanded footprint leaves the reference unchanged
throughout the collar of an inner state of the other history. -/
theorem auxiliaryInnerCollar_foreign_intermediate_eq (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
    (d : CylHistoryInnerDefect Y.history.lower) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    (H).intermediate c = ref c := by
  have hN : N₁ ≠ 0 := fun hz => by
    have hm : Y.history.lower.innerDefects.Nonempty := ⟨d.val, d.2⟩
    rw [(auxiliaryHistory_inactiveDefects Y).2 hz] at hm
    exact Finset.not_nonempty_empty hm
  let v := axisPlanePoint 1 c
  have he : charge (axisDefectSupport.axisFiber 1 (H).intermediate v) =
      charge (axisDefectSupport.axisFiber 1 ref v) := by
    by_contra hn
    exact Finset.disjoint_left.mp h (auxiliaryInnerReferenceDot_mem_of_displaced X hN v hn)
      (auxiliaryInnerCollar_dot_mem Y d v hc)
  have hv : axisColumnCube 1 v (cubeCoord c 1) = c := rfl
  rw [← hv, auxiliaryInnerIntermediate_graph X hN, auxiliaryInnerRef_graph hN]
  exact congrArg (fun z : ℤ => decide (cubeCoord c 1 < z)) he

/-- The first-stage union agrees with the original intermediate surface on the
two-square neighborhood of every inner state of the second history. -/
theorem auxiliaryOuterUnion_intermediate_eq_at_innerCollar
    (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
    (d : CylHistoryInnerDefect Y.history.lower) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    combineCylAxisDefectFamily Pₛ 0 ref
      ((H).outerDefects ∪ Y.history.lower.outerDefects)
      (auxiliaryOuterFamily_union_separated X Y h) c = Y.history.lower.intermediate c := by
  rw [Y.history.lower.intermediateIsPatch]
  symm
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.subset_union_right
  · intro a ha hChange
    rcases Finset.mem_union.mp ha with ha | ha
    · have hX := cyl_patch_changed_spin_of_member _ (H).outerSeparated a ha c hChange
      rw [← (H).intermediateIsPatch] at hX
      exact (hX (auxiliaryInnerCollar_foreign_intermediate_eq X Y h d c hc)).elim
    · exact ha

end
end TiltedIsing.Impl.Interface
