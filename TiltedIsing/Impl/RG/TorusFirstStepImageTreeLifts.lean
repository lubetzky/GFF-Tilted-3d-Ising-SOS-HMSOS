-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRelabelling
public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

/-! # Relative vertex lifts and rooted tree-line shifts -/

public section

namespace TiltedIsing.Impl.RG

variable {G : Type*} [AddGroup G] {r : ℕ}

/-- Edge shifts in parent-before-child order determine all rooted
vertex shifts, starting with zero at the root. The same definition
applies in the actual period subgroup, with no choice of a lift. -/
@[expose] def torusFirstStepTreeVertexShift
    (parent : Fin r → Fin (r + 1)) (hparent : ∀ i, (parent i).val < i.succ.val)
    (edge : Fin r → G) : Fin (r + 1) → G :=
  (measure (fun j : Fin (r + 1) => j.val)).wf.fix
    (Fin.cases (fun _ => 0) (fun i rec => rec (parent i) (hparent i) + edge i))

private theorem treeVertexShift_root
    (parent : Fin r → Fin (r + 1)) (hparent : ∀ i, (parent i).val < i.succ.val)
    (edge : Fin r → G) :
    torusFirstStepTreeVertexShift parent hparent edge 0 = 0 := by
  unfold torusFirstStepTreeVertexShift
  rw [WellFounded.fix_eq]
  rfl

/-- The shift increment on each tree line is exactly the supplied
shift, independently of the displacement on other branches. -/
theorem torusFirstStep_treeVertexShift_succ
    (parent : Fin r → Fin (r + 1)) (hparent : ∀ i, (parent i).val < i.succ.val)
    (edge : Fin r → G) (i : Fin r) :
    torusFirstStepTreeVertexShift parent hparent edge i.succ =
      torusFirstStepTreeVertexShift parent hparent edge (parent i) + edge i := by
  conv_lhs => unfold torusFirstStepTreeVertexShift; rw [WellFounded.fix_eq]
  rfl

/-- Vertex lifts relative to a pinned root and independent tree-line
shifts have equivalent index sets. This implements the rooted change
of variables in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] for the ordered contraction tree. -/
def torusFirstStep_treeShiftEquiv
    (parent : Fin r → Fin (r + 1)) (hparent : ∀ i, (parent i).val < i.succ.val) :
    (Fin r → G) ≃ (Fin r → G) where
  toFun edge i := torusFirstStepTreeVertexShift parent hparent edge i.succ
  invFun vertex i := -(Fin.cons (α := fun _ => G) 0 vertex (parent i)) + vertex i
  left_inv edge := by
    have h (i : Fin (r + 1)) :
        (Fin.cons (α := fun _ => G) 0 (fun j => torusFirstStepTreeVertexShift parent hparent edge j.succ) i : G) =
          torusFirstStepTreeVertexShift parent hparent edge i := by
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (treeVertexShift_root parent hparent edge).symm
    funext i
    change -(Fin.cons (α := fun _ => G) 0
        (fun j => torusFirstStepTreeVertexShift parent hparent edge j.succ) (parent i)) +
      torusFirstStepTreeVertexShift parent hparent edge i.succ = edge i
    rw [h, torusFirstStep_treeVertexShift_succ, ← add_assoc, neg_add_cancel, zero_add]
  right_inv vertex := by
    let full : Fin (r + 1) → G := Fin.cons (α := fun _ => G) 0 vertex
    let edge (i : Fin r) := -full (parent i) + vertex i
    have h (j : Fin (r + 1)) : torusFirstStepTreeVertexShift parent hparent edge j = full j := by
      induction j using (measure (fun j : Fin (r + 1) => j.val)).wf.induction with
      | h j ih =>
        revert ih
        refine Fin.cases ?_ (fun i ih => ?_) j
        · intro _
          exact treeVertexShift_root parent hparent edge
        · rw [torusFirstStep_treeVertexShift_succ, ih (parent i) (hparent i)]
          change full (parent i) + (-full (parent i) + vertex i) = vertex i
          rw [← add_assoc, add_neg_cancel, zero_add]
    funext i
    exact h i.succ

/-- On the original labels of a rooted Wick tree, the change of
variables is conjugate to the increasing tree-line change of variables.
Topological relabelling affects neither the root nor the edge labels. -/
def torusFirstStep_labelledTreeShiftEquiv {P : Fin r → Fin (r + 1)}
    (R : FirstTreeTopologicalRelabelling P) : (Fin r → G) ≃ (Fin r → G) :=
  let e := Equiv.arrowCongr R.children (Equiv.refl G)
  let parent (i : Fin r) : Fin (r + 1) :=
    ⟨R.parent i.val, by have := R.before i.val i.isLt; omega⟩
  e.symm.trans ((torusFirstStep_treeShiftEquiv parent fun i =>
    Nat.lt_succ_of_le (R.before i.val i.isLt)).trans e)

/-- The inverse change sends the original shift of a child to its
increment relative to its original parent, in the same tree. -/
theorem torusFirstStep_labelledTreeShiftEquiv_symm_apply {P : Fin r → Fin (r + 1)}
    (R : FirstTreeTopologicalRelabelling P) (vertex : Fin r → G) (i : Fin r) :
    (torusFirstStep_labelledTreeShiftEquiv R).symm vertex i =
      -(Fin.cons (α := fun _ => G) 0 vertex (P i)) + vertex i := by
  let j := R.children.symm i
  let parent (k : Fin r) : Fin (r + 1) :=
    ⟨R.parent k.val, by have := R.before k.val k.isLt; omega⟩
  let full : Fin (r + 1) → G := Fin.cons (α := fun _ => G) 0 vertex
  have he (k : Fin (r + 1)) :
      (Fin.cons (α := fun _ => G) 0 (fun l => vertex (R.children l)) k : G) = full (R.vertices k) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · rw [R.root]; rfl
    · rw [← R.child_label]; rfl
  change -(Fin.cons (α := fun _ => G) 0 (fun l => vertex (R.children l)) (parent j)) + vertex (R.children j) =
    -full (P i) + vertex i
  rw [he, R.parent_label, Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG
