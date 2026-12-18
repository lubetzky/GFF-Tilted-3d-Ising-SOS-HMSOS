-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWickRelabel
import Mathlib.Tactic

/-! # Re-root the actual full labelled pattern-tree weight

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The tree sum is over every original Wick tree.
Its permutation symmetry is derived from the bijection of edge sets,
so the marked-input factorial cancellation applies to this concrete
tree comparison, rather than to a postulated symmetric majorant.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Original unordered-edge form of the pattern-tree weight. -/
noncomputable def firstTreePatternWickWeight {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (p : Fin (r+1) → P) : ℝ≥0∞ :=
  (∏ i, activity (p i)) *
    ∏ e ∈ T.val, firstTreeSupportEdge k (support (p e.1.1)) (support (p e.1.2))

theorem firstTreePatternWickWeight_eq_parent {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (p : Fin (r+1) → P) :
    firstTreePatternWickWeight support activity k T p =
      firstTreePatternUnrootedTerm (firstTreeLabelledParent T) support activity k p := by
  unfold firstTreePatternWickWeight firstTreePatternUnrootedTerm
  exact congrArg (fun z => (∏ i, activity (p i))*z)
    (firstTreeWick_support_product T k hk (fun i => support (p i)))

/-- Exact termwise covariance under arbitrary input permutations. -/
theorem firstTreePatternWickWeight_relabel {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (σ : Equiv.Perm (Fin (r+1)))
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (p : Fin (r+1) → P) :
    firstTreePatternWickWeight support activity k (firstTreeWickRelabelEquiv σ T) p =
      firstTreePatternWickWeight support activity k T (p ∘ σ) := by
  unfold firstTreePatternWickWeight
  have hn : (∏ i, activity ((p ∘ σ) i)) = ∏ i, activity (p i) :=
    Fintype.prod_equiv σ _ _ (fun i => rfl)
  rw [hn]
  congr 1
  change (∏ e ∈ T.val.image (firstTreePairRelabel σ),
    firstTreeSupportEdge k (support (p e.1.1)) (support (p e.1.2))) = _
  have hinj : Function.Injective (firstTreePairRelabel σ) :=
    (firstTreePairRelabelEquiv σ).injective
  rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  apply Finset.prod_congr rfl
  intro e he
  have h := firstTreePairRelabel_endpoints σ e
  change s((firstTreePairRelabel σ e).1.1,(firstTreePairRelabel σ e).1.2) =
    s(σ e.1.1,σ e.1.2) at h
  rcases Sym2.eq_iff.mp h with h | h
  · simp only [h.1,h.2,Function.comp_apply]
  · simp only [h.1,h.2,Function.comp_apply]
    exact firstTreeSupportEdge_symm k hk _ _

/-- All original labelled trees at one input tuple. The parent
representation chooses a root only for enumeration, not for this sum. -/
noncomputable def firstTreePatternTupleWeight {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (p : Fin (r+1) → P) : ℝ≥0∞ :=
  ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    firstTreePatternUnrootedTerm (firstTreeLabelledParent T) support activity k p

/-- The full concrete pattern-tree comparison is symmetric in its
input labels. This justifies rooting it at any actual external input. -/
theorem firstTreePatternTupleWeight_symmetric {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+1) → P) :
    firstTreePatternTupleWeight support activity k (p ∘ σ) =
      firstTreePatternTupleWeight support activity k p := by
  unfold firstTreePatternTupleWeight
  simp_rw [← firstTreePatternWickWeight_eq_parent support activity k hk]
  simp_rw [← firstTreePatternWickWeight_relabel support activity k hk σ]
  exact Fintype.sum_equiv (firstTreeWickRelabelEquiv σ) _ _ (fun T => rfl)

/-- Marking an actual input in the complete pattern-tree sum cancels
exactly against the logarithmic factorial. No factorial bound or
choice of increasing tree labels is used here. -/
theorem firstTreePatternMarkedInput_factorial {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (mark : P → ℝ≥0∞) :
    (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), mark (p i)) / ((r+1).factorial : ℝ≥0∞) =
      (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p * mark (p 0)) /
        (r.factorial : ℝ≥0∞) :=
  firstTreeMarkedInput_factorial_cancel _ mark
    (firstTreePatternTupleWeight_symmetric support activity k hk)

end TiltedIsing.Impl.RG
