-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBlockCollection
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRowIndices
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerInsertion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.ColumnDisplacement
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty
import TiltedIsing.Impl.Interface.IsolatedInnerReference

/-! # Matching-cylinder insertion with disjoint revised windows

The disjoint-window tests retain all sorting dots of one collar at a time
(Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`] ).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section ReferenceFaces

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects

private theorem assignedFace_mem_reference (d : CylLiftFirstInterfaceBaseObject H F) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F d) :
    q ∈ orientedReferenceFaces (auxiliaryReference S) := by
  rcases d with C | a
  · obtain ⟨e, _, he⟩ := Set.mem_iUnion₂.mp hq
    rcases e with b | g
    · obtain ⟨_, _, hq⟩ := Set.mem_iUnion₂.mp he
      exact hq.1
    · obtain ⟨f, _, hq⟩ := Set.mem_iUnion₂.mp he
      rcases hq with ⟨rfl, _, hq⟩ | ⟨b, _, hq⟩
      · exact hq
      · obtain ⟨_, _, hq⟩ := Set.mem_iUnion₂.mp hq
        exact hq.1
  · obtain ⟨_, _, hq⟩ := Set.mem_iUnion₂.mp hq
    exact hq.1

/-- An assigned face of a live base object stays in its expanded window. -/
theorem auxiliaryLiftFirstBaseFace_mem_expandedFaces
    (d : CylLiftFirstInterfaceBaseObject H F) {q : OrientedReferenceFace}
    (hq : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F d) :
    cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryLiftFirstExpandedFaces X := by
  let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk d
  refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, ?_⟩
  rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
  refine ⟨q, ?_, rfl⟩
  let v := (plaquetteEdge q.1.1 q.1.2).1
  exact ⟨assignedFace_mem_reference X d q hq, v, by simp [v, projectedPlaquetteTriangles],
    Or.inl (Or.inl (Or.inl ⟨q, Set.mem_iUnion₂.mpr
      ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩, Or.inl rfl⟩))⟩

private theorem lowerAssignedFace_mem_component (d : CylHistoryDefect H) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryAssignedFootprint H d) :
    q ∈ cylLiftFirstHistoryFootprint H ((cylLiftFirstHistoryOverlapGraph H).connectedComponentMk d) :=
  Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

end ReferenceFaces

section Outer

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- A reference face of an actual outer state belongs to the history's expanded window. -/
theorem auxiliaryLiftFirstOuterFootprint_subset_expandedFaces
    (a : CylHistoryOuterDefect X.history.lower) :
    cylOrientedFace Pₛ '' cylLiftFirstHistoryOuterFootprint X.history.lower a ⊆
      (auxiliaryLiftFirstExpandedFaces X : Set _) := by
  rintro _ ⟨q, hq, rfl⟩
  let d : CylHistoryDefect X.history.lower := .inl a
  exact auxiliaryLiftFirstBaseFace_mem_expandedFaces X
    (cylLiftFirstInterfaceLowerBaseObject X.history.lower X.history.verticalDefects d)
    (lowerAssignedFace_mem_component X d q hq)

/-- Two outer states of actual auxiliary histories with disjoint expanded windows
have disjoint and nonadjacent cylinder supports. -/
theorem auxiliaryLiftFirstOuterSupports_cross_separated (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
    (a : CylHistoryOuterDefect X.history.lower) (b : CylHistoryOuterDefect Y.history.lower)
    (x y : CylAxisSquareTorus Pₛ 0) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 0 x y) := by
  intro hxy
  have hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := fun hz => by
    have ham : X.history.lower.outerDefects.Nonempty := ⟨a.val, a.2⟩
    rw [(auxiliaryHistory_inactiveDefects X).1 hz] at ham
    exact Finset.not_nonempty_empty ham
  obtain ⟨v, w, hv, hw, hnear⟩ :
      ∃ v w : Square, (QuotientAddGroup.mk v : CylAxisSquareTorus Pₛ 0) = x ∧
        QuotientAddGroup.mk w = y ∧ (v = w ∨ SqStarAdj v w) := by
    rcases hxy with rfl | hxy
    · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨v, v, hv, hv, Or.inl rfl⟩
    · obtain ⟨v, w, hv, hw, hh⟩ := hxy
      exact ⟨v, w, hv, hw, Or.inr hh⟩
  have hvA : v ∈ cylAxisSupportLift Pₛ 0 a.val.support := by
    change QuotientAddGroup.mk v ∈ a.val.support
    rwa [hv]
  have hwB : w ∈ cylAxisSupportLift Pₛ 0 b.val.support := by
    change QuotientAddGroup.mk w ∈ b.val.support
    rwa [hw]
  have hvB : v ∈ nbhd2 (cylAxisSupportLift Pₛ 0 b.val.support) := by
    apply mem_nbhd2_of_sqStarDist_le hwB
    rcases hnear with rfl | hnear
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, hnear.2]
      decide
  have hvA' : v ∈ nbhd2 (cylAxisSupportLift Pₛ 0 a.val.support) :=
    mem_nbhd2_of_sqStarDist_le hvA (by simp [sqStarDist_eq_supDist])
  obtain ⟨c, hc, ht, hf⟩ := axisReferenceDot_exists 0 ref
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0)
    (auxiliaryReference_hasFiberEnds S 0 hn) v
  let q : OrientedReferenceFace := ((c, 0), true)
  have hface : q ∈ orientedReferenceFaces ref :=
    ⟨by change ref c ≠ ref (c + TiltedIsing.unitVec 0); simp [ht, hf], ht⟩
  have he : axisPlanePoint 0 (c + TiltedIsing.unitVec 0) = v := by
    simpa [axisPlanePoint, TiltedIsing.unitVec] using hc
  exact Finset.disjoint_left.mp h
    (auxiliaryLiftFirstOuterFootprint_subset_expandedFaces X a ⟨q, (cylLiftFirst_dot_mem_iff Pₛ 0 ref a.val.support c true).mpr
      ⟨hface, hc ▸ hvA', he ▸ hvA'⟩, rfl⟩)
    (auxiliaryLiftFirstOuterFootprint_subset_expandedFaces Y b ⟨q, (cylLiftFirst_dot_mem_iff Pₛ 0 ref b.val.support c true).mpr
      ⟨hface, hc ▸ hvB, he ▸ hvB⟩, rfl⟩)

/-- The first-stage union of two actual histories with disjoint expanded windows
is a separated family on the common cylinder. -/
theorem auxiliaryLiftFirstOuterFamily_union_separated (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y)) :
    CylAxisDefectFamilySeparated (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects) := by
  intro a ha b hb hne x hx y hy
  rcases Finset.mem_union.mp ha with hax | hay <;> rcases Finset.mem_union.mp hb with hbx | hby
  · exact X.history.lower.outerSeparated a hax b hbx hne x hx y hy
  · exact auxiliaryLiftFirstOuterSupports_cross_separated X Y h ⟨a, hax⟩ ⟨b, hby⟩ x y hx hy
  · exact auxiliaryLiftFirstOuterSupports_cross_separated Y X h.symm ⟨a, hay⟩ ⟨b, hbx⟩ x y hx hy
  · exact Y.history.lower.outerSeparated a hay b hby hne x hx y hy

end Outer

section Vertical

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects

include hS in
private theorem auxiliaryLiftFirstLowerColumn_dot_mem_of_defectChange (z : Square) (d : CylHistoryDefect H)
    (hd : cylHistoryDefectChangesColumn H z d) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryLiftFirstExpandedFaces X := by
  have hg := isGraphConfiguration_of_antitone2_ends (auxiliaryReference_isMonotone S).2.2
    (auxiliaryReference_hasVerticalEnds S hS)
  exact auxiliaryLiftFirstBaseFace_mem_expandedFaces X (cylLiftFirstInterfaceLowerBaseObject H F d)
    (lowerAssignedFace_mem_component X d _
      (cylLiftFirstHistoryDefectChangesColumn_face_mem H hg z d hd))

include hS in
/-- An actual lower configuration changing a cube puts its column's reference dot
in the expanded window of the history, including when both lower stages are active. -/
theorem auxiliaryLiftFirstLowerColumn_dot_mem_of_change (z : Square) (k : ℤ)
    (hd : (H).intermediate (z.1, z.2, k) ≠ ref (z.1, z.2, k) ∨
      (H).finalSurface (z.1, z.2, k) ≠ ref (z.1, z.2, k)) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryLiftFirstExpandedFaces X := by
  by_cases h : (H).intermediate (z.1, z.2, k) = ref (z.1, z.2, k)
  · have hs : (H).finalSurface (z.1, z.2, k) ≠ (H).intermediate (z.1, z.2, k) := by
      rw [h]
      exact hd.resolve_left (fun hn => hn h)
    rw [(H).finalIsPatch] at hs
    obtain ⟨d, hd, hc⟩ := cyl_patch_changed_spin_member _ (H).innerSeparated _ hs
    exact auxiliaryLiftFirstLowerColumn_dot_mem_of_defectChange X hS z (Sum.inr ⟨d, hd⟩) ⟨k, hc⟩
  · rw [(H).intermediateIsPatch] at h
    obtain ⟨d, hd, hc⟩ := cyl_patch_changed_spin_member _ (H).outerSeparated _ h
    exact auxiliaryLiftFirstLowerColumn_dot_mem_of_defectChange X hS z (Sum.inl ⟨d, hd⟩) ⟨k, hc⟩

include hS in
/-- Every column in an actual vertical state's two-square collar contributes its
original reference dot to the expanded window of the history. -/
theorem auxiliaryLiftFirstVerticalCollar_dot_mem (d : ↥F) (z : Square)
    (hz : z ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    cylOrientedFace Pₛ (columnReferenceFace ref z) ∈ auxiliaryLiftFirstExpandedFaces X := by
  have hg := isGraphConfiguration_of_antitone2_ends (auxiliaryReference_isMonotone S).2.2
    (auxiliaryReference_hasVerticalEnds S hS)
  exact auxiliaryLiftFirstBaseFace_mem_expandedFaces X (Sum.inr d)
    ((cylLiftFirst_dot_mem_iff Pₛ 2 ref d.val.support _ true).mpr
      ⟨columnReferenceFace_mem ref hg z, hz, by
        simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩)

include hS in
/-- A history with disjoint expanded footprint leaves both lower configurations
unchanged throughout the collar of a vertical state of the other history. -/
theorem auxiliaryLiftFirstVerticalCollar_foreign_lower_eq (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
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
  exact Finset.disjoint_left.mp h (auxiliaryLiftFirstLowerColumn_dot_mem_of_change X hS z k hChange)
    (auxiliaryLiftFirstVerticalCollar_dot_mem Y hS d z hz)

end Vertical

section Inner

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

private theorem auxiliaryLiftFirstInnerRef_graph (h : N₁ ≠ 0) :
    AxisHeightGraph 1 ref (fun v => charge (axisDefectSupport.axisFiber 1 ref v)) :=
  axisHeightGraph_of_antitone 1 ref (auxiliaryReference_isMonotone S).2.1
    (auxiliaryReference_hasFiberEnds S 1 h)

private theorem auxiliaryLiftFirstInnerIntermediate_graph (h : N₁ ≠ 0) :
    AxisHeightGraph 1 (H).intermediate
      (fun v => charge (axisDefectSupport.axisFiber 1 (H).intermediate v)) :=
  axisHeightGraph_of_antitone 1 (H).intermediate
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos) (X.innerStep.2 h).2.1

private theorem auxiliaryLiftFirstInnerReferenceDot_mem_of_displaced
    (h : N₁ ≠ 0) (v : Square)
    (hd : charge (axisDefectSupport.axisFiber 1 (H).intermediate v) ≠
      charge (axisDefectSupport.axisFiber 1 ref v)) :
    cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v) ∈ auxiliaryLiftFirstExpandedFaces X := by
  let q := auxiliaryInnerReferenceDot S v
  have hq : q ∈ orientedReferenceFaces ref :=
    (axisColumnDot_mem_iff 1 ref _ (auxiliaryLiftFirstInnerRef_graph h) v _).mpr rfl
  have hno : q ∉ orientedReferenceFaces (H).intermediate := fun hx =>
    hd ((axisColumnDot_mem_iff 1 _ _ (auxiliaryLiftFirstInnerIntermediate_graph X h) v _).mp hx).symm
  rw [(H).intermediateIsPatch] at hno
  obtain ⟨a, ha, hrem⟩ := combineCylAxisDefectFamily_removed_face _ (H).outerSeparated q ⟨hq, hno⟩
  exact auxiliaryLiftFirstOuterFootprint_subset_expandedFaces X ⟨a, ha⟩
    ⟨q, cylLiftFirstDefectRemovedFaces_subset a hrem, rfl⟩

/-- The original second-axis dot lies in the actual expanded window throughout an
inner state's two-square neighborhood. -/
theorem auxiliaryLiftFirstInnerCollar_dot_mem (d : CylHistoryInnerDefect H) (v : Square)
    (hv : v ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v) ∈ auxiliaryLiftFirstExpandedFaces X := by
  have h : N₁ ≠ 0 := fun hz => by
    have hm : (H).innerDefects.Nonempty := ⟨d.val, d.2⟩
    rw [(auxiliaryHistory_inactiveDefects X).2 hz] at hm
    exact Finset.not_nonempty_empty hm
  let a := fun v => charge (axisDefectSupport.axisFiber 1 (H).intermediate v)
  let b := fun v => charge (axisDefectSupport.axisFiber 1 ref v)
  by_cases he : a v = b v
  · let q := auxiliaryInnerReferenceDot S v
    have hq : axisColumnDot 1 v (a v) = q := congrArg (axisColumnDot 1 v) he
    have hfoot : q ∈ cylLiftFirstHistoryInnerFootprint H d := hq ▸
      (cylLiftFirst_dot_mem_iff Pₛ 1 (H).intermediate d.val.support _ true).mpr
        (axisColumnDot_mem 1 (H).intermediate a (auxiliaryLiftFirstInnerIntermediate_graph X h) _ v hv)
    have hcar : q ∈ cylLiftFirstHistoryCarriedFootprint H d := by
      refine Set.mem_iUnion₂.mpr ⟨q, hfoot, Or.inl ⟨rfl, ?_, ?_⟩⟩
      · obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hfoot
        exact hf.1
      · exact (axisColumnDot_mem_iff 1 ref b (auxiliaryLiftFirstInnerRef_graph h) v _).mpr rfl
    let D : CylHistoryDefect H := Sum.inr d
    exact auxiliaryLiftFirstBaseFace_mem_expandedFaces X (cylLiftFirstInterfaceLowerBaseObject H F D)
      (lowerAssignedFace_mem_component X D q hcar)
  · exact auxiliaryLiftFirstInnerReferenceDot_mem_of_displaced X h v he

/-- A history with disjoint expanded footprint leaves the reference unchanged
throughout the collar of an inner state of the other history. -/
theorem auxiliaryLiftFirstInnerCollar_foreign_intermediate_eq (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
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
    exact Finset.disjoint_left.mp h (auxiliaryLiftFirstInnerReferenceDot_mem_of_displaced X hN v hn)
      (auxiliaryLiftFirstInnerCollar_dot_mem Y d v hc)
  have hv : axisColumnCube 1 v (cubeCoord c 1) = c := rfl
  rw [← hv, auxiliaryLiftFirstInnerIntermediate_graph X hN, auxiliaryLiftFirstInnerRef_graph hN]
  exact congrArg (fun z : ℤ => decide (cubeCoord c 1 < z)) he

/-- The first-stage union agrees with the original intermediate surface on the
two-square neighborhood of every inner state of the second history. -/
theorem auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar
    (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
    (d : CylHistoryInnerDefect Y.history.lower) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    combineCylAxisDefectFamily Pₛ 0 ref
      ((H).outerDefects ∪ Y.history.lower.outerDefects)
      (auxiliaryLiftFirstOuterFamily_union_separated X Y h) c = Y.history.lower.intermediate c := by
  rw [Y.history.lower.intermediateIsPatch]
  symm
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.subset_union_right
  · intro a ha hChange
    rcases Finset.mem_union.mp ha with ha | ha
    · have hX := cyl_patch_changed_spin_of_member _ (H).outerSeparated a ha c hChange
      rw [← (H).intermediateIsPatch] at hX
      exact (hX (auxiliaryLiftFirstInnerCollar_foreign_intermediate_eq X Y h d c hc)).elim
    · exact ha

end Inner

end
end TiltedIsing.Impl.Interface
