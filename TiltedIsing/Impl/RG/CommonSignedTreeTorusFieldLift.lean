-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitIndex

/-! # Whole-endpoint lifting of a retained field history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- A regular allocated field history keeps the original external assignment
alongside its balanced fast choice, tree and selected contractions. -/
abbrev PhysicalFieldRegularAllocatedHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k n : ℕ) :=
  Σ (owner : Fin (m+1) → Fin (k+1)) (p : VacuumRegularTorusAllocatedTuple D T word owner),
    TorusFirstStepBBFCoordinateIndex (d := n)
      (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p.val) l).2 != 0)

namespace PhysicalFieldRegularAllocatedHistory

variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
  {T : RGTorusShape} (hT : T ∈ D.tori)
  {E : Finset CoefficientRgEdge} {k m n : ℕ} {word : Fin (m+1) → E}
  (a : PhysicalFieldRegularAllocatedHistory D T word k n)

/-- The unreindexed torus history of the field coefficient. -/
abbrev outer :
    PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) n :=
  ⟨a.2.1.val, a.2.2⟩

/-- Relative source images and translations of all the original endpoints,
with source zero fixed at its physical position. -/
abbrev Lifts :=
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  VacuumSourceLifts (rgPeriodLattice T.basis) a.1
    (fun l => ⟨(R.source l).1 - (word l).val.1, (R.aligned l).2⟩)

/-- The same reference positions lift fast and external slots. -/
@[expose] noncomputable def referenceSlot :
    Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1))) → HexCoord :=
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  (physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    a.outer R.endpoint R.embedded R.projects).choose

/-- Each emitted field follows the translation of its own endpoint. -/
@[expose] noncomputable def liftedSlot (u : a.Lifts hT)
    (i : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1)))) : HexCoord :=
  a.referenceSlot hT i +
    (u.val.1 (firstTreeInputSlotEnum (physicalTorusOuterWords a.outer.1) i).1).val

/-- Lifted slots, including the external ones, remain in their translated
endpoint supports and project to the original quotient position. -/
theorem liftedSlot_spec (u : a.Lifts hT)
    (i : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1)))) :
    let w := physicalTorusOuterWords a.outer.1
    let l := firstTreeInputSlotLabel w i
    let v := (firstTreeInputSlotEnum w i).1
    let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
    ((a.liftedSlot hT u i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
      rgBerezinCoordinateIndex T l.1 ∧
    (a.liftedSlot hT u i, decide (l.2 = 0)) ∈
      ((lastModeUVTranslateInput (u.val.1 v).val (R.endpoint v)).support : Set HexVertex) := by
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  exact ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    a.outer R.endpoint R.embedded R.projects).choose_spec u.val.1).1 i

/-- Selected edges of this field history in their original line order. -/
abbrev Line := Fin a.outer.2.2.1.val.toList.length

/-- The two original positions of every selected fast line. -/
@[expose] noncomputable def lineSites : a.Line → HexCoord × HexCoord :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let hist := i.2.2.2.1.val
  let x := a.referenceSlot hT
  fun l =>
    (x (firstTreeRoleBlackSlot role i.2.1.property (jetKernelOneStepHistoryBlackEmbedding hist l)),
      x (firstTreeRoleWhiteSlot role i.2.1.property (jetKernelOneStepHistoryWhiteEmbedding hist l)))

/-- Reindex the whole tree lift by the images of its selected fast lines.
The external assignment remains fixed throughout the equivalence. -/
@[expose] noncomputable def lineLiftEquiv : a.Lifts hT ≃ (a.Line → rgPeriodLattice T.basis) :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let hist := i.2.2.2.1.val
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  vacuumSourceLifts_equiv (Γ := rgPeriodLattice T.basis) i.2.2.1.val i.2.2.1.property
    (f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding hist) a.1
    (fun l => ⟨(R.source l).1 - (word l).val.1, (R.aligned l).2⟩)

/-- The shortest representatives lift the entire field tree once. -/
@[expose] noncomputable def shortestLift : a.Lifts hT :=
  (a.lineLiftEquiv hT).symm fun l =>
    vacuumTreeShortestShift (rgPeriodLattice T.basis) ((a.lineSites hT l).1 - (a.lineSites hT l).2)

/-- Length of the original selected line after lifting. -/
@[expose] noncomputable def selectedLength (u : a.Lifts hT) (l : a.Line) : ℝ :=
  momentumNorm (rgIntegerDisplacement
    ((a.lineSites hT l).1 - (a.lineSites hT l).2 + ((a.lineLiftEquiv hT u) l).val))

/-- The length includes the connecting trees of the endpoints supporting
the external fields as well as those supporting the fast fields. -/
@[expose] noncomputable def treeLength (u : a.Lifts hT) : ℝ :=
  (∑ v, vacuumInputConnectingLength ((vacuumRegularLiftReference D T hT word a.1 a.2.1).endpoint v)) +
    ∑ l : a.Line, a.selectedLength hT u l

/-- The shortest representative minimizes the total length in its fibre. -/
theorem shortestLift_length_le (u : a.Lifts hT) :
    a.treeLength hT (a.shortestLift hT) ≤ a.treeLength hT u := by
  unfold treeLength selectedLength shortestLift
  simp only [Equiv.apply_symm_apply]
  exact add_le_add_right (Finset.sum_le_sum fun l _ => vacuumTreeShortestShift_length_le
    (rgPeriodLattice T.basis) ((a.lineSites hT l).1 - (a.lineSites hT l).2) _) _

/-- The strictly short part of a field fibre has at most one lift.
A lift on the length boundary belongs to the long sector. -/
theorem shortLift_iff (u : a.Lifts hT) :
    a.treeLength hT u < vacuumTreeSystole T / 4 ↔
      u = a.shortestLift hT ∧ a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4 := by
  constructor
  · intro h
    refine ⟨?_, (a.shortestLift_length_le hT u).trans_lt h⟩
    apply (a.lineLiftEquiv hT).injective
    funext l
    unfold shortestLift
    rw [Equiv.apply_symm_apply]
    symm
    apply vacuumTreeShortestShift_eq_of_short
    have hnonneg (l : a.Line) : 0 ≤ a.selectedLength hT u l := momentumNorm_nonneg _
    have hline : a.selectedLength hT u l ≤ ∑ j : a.Line, a.selectedLength hT u j :=
      Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ l)
    have hinput : 0 ≤ ∑ v, vacuumInputConnectingLength
        ((vacuumRegularLiftReference D T hT word a.1 a.2.1).endpoint v) :=
      Finset.sum_nonneg fun v _ => vacuumInputConnectingLength_nonneg _
    have htotal : a.selectedLength hT u l ≤ a.treeLength hT u :=
      hline.trans (le_add_of_nonneg_left hinput)
    change 2 * a.selectedLength hT u l < _
    linarith only [htotal, hnonneg l, h]
  · rintro ⟨rfl, h⟩
    exact h

end PhysicalFieldRegularAllocatedHistory

end TiltedIsing.Impl.RG.Packet3

