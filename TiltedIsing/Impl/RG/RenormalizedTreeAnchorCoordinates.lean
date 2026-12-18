-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialInfinite
import Mathlib.Tactic

/-!
# Infinite-lattice anchor coordinates of a rooted spanning tree

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: summing spanning propagators in ℓ¹ requires changing
from endpoint anchors to edge displacements. Number the root zero and
each child after its parent. These are coordinates on a finite rooted
spanning tree, not a replacement definition of the GN amplitudes.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reconstruct anchor positions from tree-edge displacements, with the
root pinned to zero. `hp` is a topological numbering of the parent map. -/
@[expose] def renormalizedTreeAnchorPosition {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (d : Fin n → X) (j : Fin (n + 1)) : X :=
  if h : j.val = 0 then 0 else
    let i : Fin n := ⟨j.val - 1, by omega⟩
    renormalizedTreeAnchorPosition parent hp d (parent i) + d i
termination_by j.val
decreasing_by
  have hi := hp (⟨j.val - 1, by omega⟩ : Fin n)
  dsimp at hi
  omega

@[simp] theorem renormalizedTreeAnchorPosition_zero {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (d : Fin n → X) : renormalizedTreeAnchorPosition parent hp d 0 = 0 := by
  rw [renormalizedTreeAnchorPosition]
  simp

/-- Each spanning edge has exactly its prescribed displacement. -/
theorem renormalizedTreeAnchorPosition_succ {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (d : Fin n → X) (i : Fin n) :
    renormalizedTreeAnchorPosition parent hp d i.succ =
      renormalizedTreeAnchorPosition parent hp d (parent i) + d i := by
  rw [renormalizedTreeAnchorPosition]
  simp

/-- Taking differences and reconstructing recovers every pinned anchor
tuple. The proof follows only paths inside the rooted spanning tree. -/
theorem renormalizedTreeAnchorPosition_reconstruct {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (x : Fin (n + 1) → X) (hx : x 0 = 0) (j : Fin (n + 1)) :
    renormalizedTreeAnchorPosition parent hp (fun i => x i.succ - x (parent i)) j = x j := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | h m ih =>
      by_cases hz : j.val = 0
      · have hj0 : j = 0 := Fin.ext hz
        subst j
        simpa using hx.symm
      · let i : Fin n := ⟨j.val - 1, by omega⟩
        have hji : j = i.succ := Fin.ext (by dsimp [i]; omega)
        rw [hji, renormalizedTreeAnchorPosition_succ]
        have hpi : (parent i).val < m := by
          have hi := hp i
          have hiv : i.val = j.val - 1 := rfl
          omega
        rw [ih (parent i).val hpi (parent i) rfl]
        rw [← hji]
        exact add_sub_cancel _ _

/-- Anchored positions and independent spanning-edge displacements are
in bijection on the infinite lattice as well as on any additive group. -/
@[expose] def renormalizedTreeAnchorEquiv {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val) :
    (Fin n → X) ≃ {x : Fin (n + 1) → X // x 0 = 0} where
  toFun d := ⟨renormalizedTreeAnchorPosition parent hp d,
    renormalizedTreeAnchorPosition_zero parent hp d⟩
  invFun x i := x.1 i.succ - x.1 (parent i)
  left_inv d := by
    funext i
    change renormalizedTreeAnchorPosition parent hp d i.succ -
      renormalizedTreeAnchorPosition parent hp d (parent i) = d i
    rw [renormalizedTreeAnchorPosition_succ]
    exact add_sub_cancel_left _ _
  right_inv x := by
    apply Subtype.ext
    funext j
    exact renormalizedTreeAnchorPosition_reconstruct parent hp x.1 x.2 j

/-- Fixed offsets of shell lines are translations of independent edge
displacements. Translation is a bijection, so it creates no volume factor. -/
@[expose] def renormalizedTreeShiftedAnchorEquiv {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (offset : Fin n → X) :
    (Fin n → X) ≃ {x : Fin (n + 1) → X // x 0 = 0} :=
  (Equiv.addRight offset).trans (renormalizedTreeAnchorEquiv parent hp)

/-- Absolute ℓ¹ convolution along an actual rooted spanning tree.
The sum is over the pinned anchor tuples, not independent substitute
positions. Its bound is the product of individual shell row sums. -/
theorem renormalizedTreeAnchor_product_summable
    {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (row : Fin n → X → ℝ) (B : Fin n → ℝ)
    (hn : ∀ i y, 0 ≤ row i y) (hs : ∀ i, Summable (row i))
    (hb : ∀ i, ∑' y, row i y ≤ B i) :
    Summable (fun x : {x : Fin (n + 1) → X // x 0 = 0} =>
      ∏ i, row i (x.1 i.succ - x.1 (parent i))) ∧
      (∑' x : {x : Fin (n + 1) → X // x 0 = 0},
        ∏ i, row i (x.1 i.succ - x.1 (parent i))) ≤ ∏ i, B i := by
  let e := renormalizedTreeAnchorEquiv (X := X) parent hp
  have h := shortMemory_infinite_product_rows row B hn hs hb
  have heq (d : Fin n → X) :
      (∏ i, row i ((e d).1 i.succ - (e d).1 (parent i))) = ∏ i, row i (d i) := by
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact congrFun (e.left_inv d) i
  refine ⟨e.summable_iff.mp (by simpa only [Function.comp_def, heq] using h.1), ?_⟩
  rw [← e.tsum_eq]
  simpa only [heq] using h.2

/-- The rooted anchor convolution bound is independent of all offsets
of the shell lines. These offsets contain the relative field positions
inside the child kernels (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTreeAnchor_shifted_product_summable
    {X : Type*} [AddCommGroup X] {n : ℕ}
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (row : Fin n → X → ℝ) (offset : Fin n → X) (B : Fin n → ℝ)
    (hn : ∀ i y, 0 ≤ row i y) (hs : ∀ i, Summable (row i))
    (hb : ∀ i, ∑' y, row i y ≤ B i) :
    Summable (fun x : {x : Fin (n + 1) → X // x 0 = 0} =>
      ∏ i, row i (x.1 i.succ - x.1 (parent i) + offset i)) ∧
      (∑' x : {x : Fin (n + 1) → X // x 0 = 0},
        ∏ i, row i (x.1 i.succ - x.1 (parent i) + offset i)) ≤ ∏ i, B i := by
  have hshift (i : Fin n) : Summable (fun y => row i (y + offset i)) :=
    (Equiv.addRight (offset i)).summable_iff.mpr (hs i)
  have hsum (i : Fin n) : (∑' y, row i (y + offset i)) ≤ B i := by
    exact (show (∑' y, row i (y + offset i)) = ∑' y, row i y from
      (Equiv.addRight (offset i)).tsum_eq (row i)).le.trans (hb i)
  exact renormalizedTreeAnchor_product_summable parent hp (fun i y => row i (y + offset i))
    B (fun i y => hn i _) hshift hsum

end TiltedIsing.Impl.RG
