-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # The regular vacuum sum split at a quarter of the period -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

section
variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
  {T : RGTorusShape} (hT : T ∈ D.tori)
  {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
  (a : VacuumRegularAllocatedHistory D T (k := k+1) e)

/-- The indexed selected edges of the original Wick history. -/
abbrev VacuumRegularAllocatedHistory.Line := Fin a.outer.2.2.1.val.toList.length

/-- The two positions of each selected line in the endpoint reference
charts, in the original oriented contraction order. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.lineSites :
    a.Line → HexCoord × HexCoord :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let hist := i.2.2.2.1.val
  let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
  fun l => (x (bs (jetKernelOneStepHistoryBlackEmbedding hist l)),
    x (ws (jetKernelOneStepHistoryWhiteEmbedding hist l)))

/-- Translate whole endpoints by the selected line images, with the
first source pinned at its prescribed position. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.lineLiftEquiv :
    a.Lifts hT ≃ (a.Line → rgPeriodLattice T.basis) :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let hist := i.2.2.2.1.val
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  vacuumSourceLifts_equiv (Γ := rgPeriodLattice T.basis) i.2.2.1.val i.2.2.1.property
    (f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding hist) a.1
    (fun l => ⟨(R.source l).1 - (e l).val.1, (R.aligned l).2⟩)

/-- Lift the torus tree using shortest representatives of its selected
edges. The internal trees are on the regular endpoint reference supports. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.shortestLift : a.Lifts hT :=
  (a.lineLiftEquiv hT).symm (fun l =>
    vacuumTreeShortestShift (rgPeriodLattice T.basis)
      ((a.lineSites hT l).1 - (a.lineSites hT l).2))

/-- Euclidean length of the selected edge on a complete lift. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.selectedLength (u : a.Lifts hT) (l : a.Line) : ℝ :=
  momentumNorm (rgIntegerDisplacement
    ((a.lineSites hT l).1 - (a.lineSites hT l).2 + ((a.lineLiftEquiv hT u) l).val))

private theorem selectedLength_nonneg (u : a.Lifts hT) (l : a.Line) :
    0 ≤ a.selectedLength hT u l :=
  momentumNorm_nonneg _

/-- Total Euclidean length, including the edge lengths of the internal
connecting trees of all endpoints. The plane uses the actual line
displacements and the torus evaluates at `shortestLift`. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.treeLength (u : a.Lifts hT) : ℝ :=
  (∑ v, vacuumInputConnectingLength ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v)) +
    ∑ l : a.Line, a.selectedLength hT u l

/-- The shortest torus lift minimizes over the complete regular planar fibre. -/
theorem VacuumRegularAllocatedHistory.shortestLift_length_le (u : a.Lifts hT) :
    a.treeLength hT (a.shortestLift hT) ≤ a.treeLength hT u := by
  unfold VacuumRegularAllocatedHistory.treeLength VacuumRegularAllocatedHistory.selectedLength
    VacuumRegularAllocatedHistory.shortestLift
  simp only [Equiv.apply_symm_apply]
  exact add_le_add_right (Finset.sum_le_sum fun l _ => vacuumTreeShortestShift_length_le
    (rgPeriodLattice T.basis) ((a.lineSites hT l).1 - (a.lineSites hT l).2) _) _

/-- A short plane lift must be the unique shortest torus lift. Equality
at the length cutoff is assigned to the long class. -/
theorem VacuumRegularAllocatedHistory.shortLift_eq (u : a.Lifts hT)
    (h : a.treeLength hT u < vacuumTreeSystole T / 4) :
    u = a.shortestLift hT := by
  apply (a.lineLiftEquiv hT).injective
  funext l
  unfold VacuumRegularAllocatedHistory.shortestLift
  rw [Equiv.apply_symm_apply]
  symm
  apply vacuumTreeShortestShift_eq_of_short
  have hline : a.selectedLength hT u l ≤ ∑ j : a.Line, a.selectedLength hT u j :=
    Finset.single_le_sum (fun j _ => selectedLength_nonneg hT a u j) (Finset.mem_univ l)
  have hinput : 0 ≤ ∑ v, vacuumInputConnectingLength
      ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v) :=
    Finset.sum_nonneg fun v _ => vacuumInputConnectingLength_nonneg _
  have hh : a.selectedLength hT u l ≤ a.treeLength hT u :=
    hline.trans (le_add_of_nonneg_left hinput)
  have hn := selectedLength_nonneg hT a u l
  change 2 * a.selectedLength hT u l < _
  linarith only [hh, hn, h]

/-- The two short domains describe the same lift. The plane includes all
translations and relative source images in its long complement. -/
theorem VacuumRegularAllocatedHistory.shortLift_iff (u : a.Lifts hT) :
    a.treeLength hT u < vacuumTreeSystole T / 4 ↔
      u = a.shortestLift hT ∧ a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4 := by
  constructor
  · intro h
    exact ⟨a.shortLift_eq hT u h, (a.shortestLift_length_le hT u).trans_lt h⟩
  · rintro ⟨rfl, h⟩
    exact h

end

/-- The split index for the vacuum defect. There is one unmixed torus
contraction per long regular history and one unmixed plane contraction
per long lift at either cutoff. Short rows mark the selected line or
the residual entry. Exceptional and omitted indices retain their first
large endpoint. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
inductive PhysicalVacuumTreeSplitIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) where
  | short (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
      (h : a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4) (change : a.Change)
  | longTorus (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
      (h : vacuumTreeSystole T / 4 ≤ a.treeLength hT (a.shortestLift hT))
  | longPlane (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
      (u : a.Lifts hT) (h : vacuumTreeSystole T / 4 ≤ a.treeLength hT u)
  | exceptional
      (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0)
      (owner : Fin (m+1) → Fin (k+1)) (incident : VacuumTorusAllocationIncident e owner i.1)
      (endpoint : VacuumFirstExceptionalEndpoint D i.1) (change : PhysicalVacuumCovarianceChange i)
  | omitted (owner : Fin (m+1) → Fin (k+1))
      (row : VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)

end TiltedIsing.Impl.RG.Packet3

