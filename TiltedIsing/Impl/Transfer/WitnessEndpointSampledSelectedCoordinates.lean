-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.Tactic

/-! # Independent displacements of selected BBF occurrences -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Fix the relative positions of all occurrences
in their own vertices. On each compatible Wick history the pinned
vertex anchors can be parametrized by the actual black-minus-white
displacement of every selected line. Relative offsets and the two
possible colours of a child merely translate or reverse that line's
coordinate, with no multiplicity. -/
theorem witnessEndpoint_selectedDisplacementEquiv
    {X : Type*} [AddCommGroup X] {r q : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (black white : Fin q → Fin (r + 1))
    (h : JetKernelOneStepCompatibleHistories S.toList black white)
    (l w : Fin q → X) :
    let I := Fin S.toList.length
    let bi := jetKernelOneStepHistoryBlackEmbedding h.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.val
    ∃ e : {x : Fin (r + 1) → X // x root = 0} ≃ (I → X),
      ∀ x i, e x i = (l (bi i) + x.val (black (bi i))) -
        (w (wi i) + x.val (white (wi i))) := by
  classical
  intro I bi wi
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e => e.val.2) S
  let ht := wickSpanningTrees_isTree hS
  let C := {v : Fin (r + 1) // v ≠ root}
  let parent := renormalizedAnchorParent G ht.connected root
  let edge := jetKernelOneStepParentLineIndex S hS root
  let flip (c : C) : X ≃ X :=
    if black (bi (edge c)) = c.val then Equiv.refl X else Equiv.neg X
  let offset (i : I) := l (bi i) - w (wi i)
  let e := (((renormalizedGraphAnchorEquiv (X := X) G ht.connected root).symm.trans
    (Equiv.piCongrRight flip)).trans (Equiv.arrowCongr edge (Equiv.refl X))).trans
    (Equiv.addRight offset)
  refine ⟨e, fun x i => ?_⟩
  obtain ⟨c, rfl⟩ := edge.surjective i
  have hEnds : s(black (bi (edge c)), white (wi (edge c))) = s(c.val, parent c) :=
    jetKernelOneStep_parent_line_endpoints S hS root black white h c
  have he : e x (edge c) = flip c (x.val c.val - x.val (parent c)) + offset (edge c) := by
    simp [e, Equiv.arrowCongr_apply, renormalizedGraphAnchorEquiv, parent]
  rw [he]
  rcases Sym2.eq_iff.mp hEnds with h | h
  · simp only [flip, h.1, h.2, ite_true, Equiv.refl_apply, offset]
    abel
  · have hne : parent c ≠ c.val :=
      (renormalizedAnchorParent_adj G ht.connected root c).ne.symm
    simp only [flip, h.1, h.2, hne, ite_false, Equiv.neg_apply, offset]
    abel

end TiltedIsing.Impl.Transfer
