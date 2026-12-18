-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRankOrder
public import TiltedIsing.Impl.RG.FirstTreesIncreasingFactorials
import Mathlib.Tactic

/-! # Change of variables from Wick trees to increasing parent labels

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Rooting is on the original labelled vertex set.
The permutation is used once as an exact change of summation variables;
it is never summed over and creates no factorial cost.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Restrict a root-preserving label permutation to the nonroot labels. -/
@[expose] def firstTreeNonrootEquiv {r : ℕ} (e : Fin (r+1) ≃ Fin (r+1))
    (hzero : e 0 = 0) : Fin r ≃ Fin r where
  toFun i := (e i.succ).pred (by
    intro h
    have : e i.succ = e 0 := h.trans hzero.symm
    exact Fin.succ_ne_zero i (e.injective this))
  invFun i := (e.symm i.succ).pred (by
    intro h
    have : i.succ = 0 := by simpa [hzero] using congrArg e h
    exact Fin.succ_ne_zero i this)
  left_inv i := by
    apply Fin.succ_injective
    simp only [Fin.succ_pred, Equiv.symm_apply_apply, Fin.pred_succ]
  right_inv i := by
    apply Fin.succ_injective
    simp only [Fin.succ_pred, Equiv.apply_symm_apply, Fin.pred_succ]

theorem firstTreeNonrootEquiv_succ {r : ℕ} (e : Fin (r+1) ≃ Fin (r+1))
    (hzero : e 0 = 0) (i : Fin r) :
    (firstTreeNonrootEquiv e hzero i).succ = e i.succ := by
  simp [firstTreeNonrootEquiv]

/-- A topological relabelling of one rooted parent assignment.
It records both the vertex and nonroot permutations and their exact
compatibility with each original parent edge. -/
structure FirstTreeTopologicalRelabelling {r : ℕ} (P : Fin r → Fin (r+1)) where
  vertices : Fin (r+1) ≃ Fin (r+1)
  children : Fin r ≃ Fin r
  root : vertices 0 = 0
  parent : ℕ → ℕ
  before : ∀ i < r, parent i ≤ i
  child_label : ∀ i, (children i).succ = vertices i.succ
  parent_label : ∀ i : Fin r,
    vertices ⟨parent i.val, by have := before i.val i.isLt; omega⟩ = P (children i)

/-- Sorting actual root distances constructs a compatible topological
relabelling of every Wick tree. Values of `parent` outside the `r`
nonroot labels are unused in the finite carrier. -/
theorem firstTreeWick_exists_relabelling {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}) :
    Nonempty (FirstTreeTopologicalRelabelling (firstTreeLabelledParent S)) := by
  obtain ⟨e,he0,he⟩ := firstTreeWick_rooted_enumeration S
  let c := firstTreeNonrootEquiv e he0
  let p : ℕ → ℕ := fun j => if h : j < r then
    (e.symm (firstTreeLabelledParent S (c ⟨j,h⟩))).val else 0
  have hp (i : ℕ) (hi : i < r) : p i ≤ i := by
    have h := he (c ⟨i,hi⟩)
    rw [firstTreeNonrootEquiv_succ, Equiv.symm_apply_apply] at h
    simpa only [p, dite_eq_left hi, Fin.lt_def, Fin.val_succ] using
      (show (e.symm (firstTreeLabelledParent S (c ⟨i,hi⟩))).val ≤ i from by
        exact Nat.lt_succ_iff.mp h)
  refine ⟨⟨e,c,he0,p,hp,fun i => firstTreeNonrootEquiv_succ e he0 i,?_⟩⟩
  intro i
  have hi : p i.val = (e.symm (firstTreeLabelledParent S (c i))).val := by simp [p]
  have hv : (⟨p i.val, by have := hp i.val i.isLt; omega⟩ : Fin (r+1)) =
      e.symm (firstTreeLabelledParent S (c i)) := Fin.ext hi
  rw [hv, Equiv.apply_symm_apply]

/-- Original labelled rooted support term for a prescribed parent map.
It is a product over actual node supports and actual endpoint sums. -/
@[expose] noncomputable def firstTreeParentSupportTerm {X : Type*} {r : ℕ}
    (P : Fin r → Fin (r+1)) (b : Finset X → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (x : X) (S : Fin (r+1) → Finset X) : ℝ≥0∞ :=
  (if x ∈ S 0 then ∏ i, b (S i) else 0) *
    ∏ j, firstTreeSupportEdge k (S (P j)) (S j.succ)

/-- Pointwise relabelling identity for the support summand. Both
permutations are bijections, so neither node nor edge multiplicities
change. -/
theorem firstTreeParentSupportTerm_relabel {X : Type*} {r : ℕ}
    (P : Fin r → Fin (r+1)) (R : FirstTreeTopologicalRelabelling P)
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (x : X) (S : Fin (r+1) → Finset X) :
    firstTreeParentSupportTerm P b k x (S ∘ R.vertices.symm) =
      firstTreeIncreasingTerm r R.parent R.before (fun _ => b) k x S := by
  have hr : R.vertices.symm 0 = 0 := R.vertices.injective (by simp [R.root])
  have hn : (∏ i, b (S (R.vertices.symm i))) = ∏ i, b (S i) :=
    R.vertices.symm.prod_comp (fun i => b (S i))
  have he : (∏ j : Fin r, firstTreeSupportEdge k
      (S (R.vertices.symm (P j))) (S (R.vertices.symm j.succ))) =
      ∏ i : Fin r, firstTreeSupportEdge k
        (S ⟨R.parent i.val, by have := R.before i.val i.isLt; omega⟩) (S i.succ) := by
    rw [← R.children.prod_comp]
    apply Finset.prod_congr rfl
    intro i hi
    rw [R.child_label]
    rw [← R.parent_label, R.vertices.symm_apply_apply, R.vertices.symm_apply_apply]
  simp only [firstTreeParentSupportTerm, firstTreeIncreasingTerm,
    Function.comp_apply, hr, hn, he]

/-- Exact change of variables in the infinite support sum, with no
assumption of its convergence. This is nonnegative Fubini. -/
theorem firstTreeParentSupportSum_relabel {X : Type*} {r : ℕ}
    (P : Fin r → Fin (r+1)) (R : FirstTreeTopologicalRelabelling P)
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X) :
    (∑' S, firstTreeParentSupportTerm P b k x S) =
      ∑' S, firstTreeIncreasingTerm r R.parent R.before (fun _ => b) k x S := by
  let e := Equiv.arrowCongr R.vertices (Equiv.refl (Finset X))
  rw [← e.tsum_eq]
  apply tsum_congr
  intro S
  exact firstTreeParentSupportTerm_relabel P R b k x S

end TiltedIsing.Impl.RG
