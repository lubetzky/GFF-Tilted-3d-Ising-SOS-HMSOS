-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSymmetry
import Mathlib.Tactic

/-! # Explicit finite-depth marked trees and their symmetry factors

See the proof of Lemma 5.11 [`lem:rooted-tree`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This carrier records every child,
both attachment marks, and every input support. Its weights retain the
factorial at every branching vertex. This is a positive combinatorial
majorant, not a definition of an effective Grassmann coefficient.
-/

public section
open Classical
open scoped BigOperators ENNReal
universe u v
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl

/-- One child: a parent mark, a child mark, a support containing the
child mark, and a decorated subtree on that support. -/
@[expose] def FirstTreeChildCarrier {V : Type u} (A : Finset V → Type v) (S : Finset V) : Type (max u v) :=
  Σ _x : {x // x ∈ S}, Σ y : V, Σ S' : {S' : Finset V // y ∈ S'}, A S'.val

/-- Ordered rooted marked trees of height at most `h`. The root support
is fixed; every vertex can have an arbitrary finite number of children. -/
@[expose] def FirstTreeDepthCarrier (V : Type u) : ℕ → Finset V → Type u
  | 0, _ => PUnit
  | h+1, S => Σ n : ℕ, Fin n → FirstTreeChildCarrier (FirstTreeDepthCarrier V h) S

/-- Edge and subtree weight of an explicit child. -/
@[expose] noncomputable def firstTreeChildTerm {V : Type*} {A : Finset V → Type*}
    (k : V → V → ℝ≥0∞) (w : ∀ S, A S → ℝ≥0∞) {S : Finset V}
    (c : FirstTreeChildCarrier A S) : ℝ≥0∞ :=
  k c.1.val c.2.1 * w c.2.2.1.val c.2.2.2

/-- Weight of one finite-depth marked tree, including each branching
factorial. Leaves carry the actual support activity. -/
@[expose] noncomputable def firstTreeDepthTerm {V : Type*}
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) :
    ∀ h S, FirstTreeDepthCarrier V h S → ℝ≥0∞
  | 0, S, _ => b S
  | h+1, S, t => b S *
      ((∏ i, firstTreeChildTerm k (firstTreeDepthTerm b k h) (t.2 i)) /
        (t.1.factorial : ℝ≥0∞))

/-- Sum over child decorations is exactly the attachment sum in the
rooted recursion; support fibres are not replaced by suprema. -/
theorem firstTreeChildTerm_sum {V : Type*} [Countable V]
    {A : Finset V → Type*} (k : V → V → ℝ≥0∞) (w : ∀ S, A S → ℝ≥0∞)
    (S : Finset V) :
    (∑' c : FirstTreeChildCarrier A S, firstTreeChildTerm k w c) =
      ∑ x ∈ S, rootedTreeChildWeight k (fun S' => ∑' t, w S' t) x := by
  simp only [FirstTreeChildCarrier, firstTreeChildTerm, ENNReal.tsum_sigma',
    ENNReal.tsum_mul_left, rootedTreeChildWeight]
  rw [tsum_fintype]
  exact Finset.sum_coe_sort S (fun x =>
    ∑' y, k x y * ∑' S' : {S' : Finset V // y ∈ S'}, ∑' t, w S'.val t)

/-- The complete explicit finite-depth sum agrees with the recursion whenever its attachment sums are finite. This hypothesis is
on the positive comparison object, not an extra premise of a source node. -/
theorem firstTreeDepthTerm_sum {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞)
    (hfinite : ∀ h S,
      (∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k h) x) ≠ ∞) :
    ∀ h S, (∑' t : FirstTreeDepthCarrier V h S, firstTreeDepthTerm b k h S t) =
      treeSumHeight b k h S := by
  intro h
  induction h with
  | zero => intro S; simp [FirstTreeDepthCarrier, firstTreeDepthTerm, treeSumHeight]
  | succ h ih =>
    intro S
    change (∑' t : Σ n : ℕ, Fin n → FirstTreeChildCarrier (FirstTreeDepthCarrier V h) S,
      b S * ((∏ i, firstTreeChildTerm k (firstTreeDepthTerm b k h) (t.2 i)) /
        (t.1.factorial : ℝ≥0∞))) = _
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    simp_rw [← div_eq_mul_inv]
    have hchild : (∑' c : FirstTreeChildCarrier (FirstTreeDepthCarrier V h) S,
        firstTreeChildTerm k (firstTreeDepthTerm b k h) c) =
        ∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k h) x := by
      rw [firstTreeChildTerm_sum]
      simp_rw [ih]
    rw [firstTreeChildren_exponential _ (by rw [hchild]; exact hfinite h S), hchild]
    rfl

end TiltedIsing.Impl.RG
