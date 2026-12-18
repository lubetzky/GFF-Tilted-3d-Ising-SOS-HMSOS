-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRelabelling
import Mathlib.Tactic

/-! # Degree-moment bound for the original labelled Wick trees

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Topological relabelling transports the child counts
exactly. Combining it with leaf elimination gives a bound for the
support product sum on each original Wick spanning tree.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Relabelling preserves the number of children at every vertex. -/
theorem firstTreeRelabelling_childCount {r : ℕ} (P : Fin r → Fin (r+1))
    (R : FirstTreeTopologicalRelabelling P) (i : Fin (r+1)) :
    firstTreeIncreasingChildren r R.parent i.val = firstTreeChildCount P (R.vertices i) := by
  have he (j : Fin r) : R.parent j.val = i.val ↔ P (R.children j) = R.vertices i := by
    constructor
    · intro h
      rw [← R.parent_label]
      congr 1
      exact Fin.ext h
    · intro h
      have h' := R.vertices.injective ((R.parent_label j).trans h)
      exact congrArg Fin.val h'
  simp only [firstTreeIncreasingChildren, firstTreeChildCount,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [he]
  convert R.children.sum_comp (fun j => if P j = R.vertices i then (1 : ℕ) else 0) using 1 <;>
    apply Finset.sum_congr rfl <;> intro j hj <;> split_ifs <;> rfl

/-- The complete product of child factorials is unchanged. -/
theorem firstTreeRelabelling_childFactorials {r : ℕ} (P : Fin r → Fin (r+1))
    (R : FirstTreeTopologicalRelabelling P) :
    (∏ i : Fin (r+1), (firstTreeIncreasingChildren r R.parent i.val).factorial) =
      firstTreeChildFactorials P := by
  simp_rw [firstTreeRelabelling_childCount P R]
  exact R.vertices.prod_comp (fun i => (firstTreeChildCount P i).factorial)

/-- A child-factorial bound for the original parent-labelled support
partition, provided with an actual topological relabelling. -/
theorem firstTreeParentSupportSum_factorial_bound {X : Type*} [Countable X] {r : ℕ}
    (P : Fin r → Fin (r+1)) (R : FirstTreeTopologicalRelabelling P)
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) :
    (∑' S, firstTreeParentSupportTerm P b k x S) ≤
      δ*(G*δ/(ENNReal.ofReal u))^r * (firstTreeChildFactorials P : ℝ≥0∞) := by
  rw [firstTreeParentSupportSum_relabel P R]
  convert firstTreeIncreasingSum_factorial_bound r R.parent R.before b k u hu G δ hrow hb x using 1
  rw [← firstTreeRelabelling_childFactorials P R]
  simp only [Nat.cast_prod]

/-- Every actual Wick tree satisfies the degree-moment bound. The
topological relabelling is constructed, rather than assumed. -/
theorem firstTreeWickSupportSum_factorial_bound {X : Type*} [Countable X] {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees})
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) :
    (∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) b k x T) ≤
      δ*(G*δ/(ENNReal.ofReal u))^r *
        (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞) := by
  obtain ⟨R⟩ := firstTreeWick_exists_relabelling S
  exact firstTreeParentSupportSum_factorial_bound _ R b k u hu G δ hrow hb x

end TiltedIsing.Impl.RG
