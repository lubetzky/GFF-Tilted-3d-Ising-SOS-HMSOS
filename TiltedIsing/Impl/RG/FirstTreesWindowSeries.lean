-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # One free translation in the finite-window pattern-tree sum

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A nonempty first input is rooted at one of its sites
in the window. Summing this root is the only volume factor. All input
tuples and all labelled trees, with their rooted factorial, are retained.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Unrooted positive tree term on an actual tuple of input patterns. -/
noncomputable def firstTreePatternUnrootedTerm {P X : Type*} {r : ℕ}
    (parent : Fin r → Fin (r+1)) (support : P → Finset X)
    (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞) (p : Fin (r+1) → P) : ℝ≥0∞ :=
  (∏ i, activity (p i)) * ∏ j : Fin r, firstTreeSupportEdge k
    (support (p (parent j))) (support (p j.succ))

/-- The unrooted sum with the rooted factorial. Since the actual
logarithmic cumulant uses (r+1)!, this is a majorant with no missing
input-rooting factor. -/
noncomputable def firstTreeWindowPatternSeries {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' r : ℕ,
    (∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
      ∑' p : Fin (r+1) → P,
        firstTreePatternUnrootedTerm (firstTreeLabelledParent T) support activity k p) /
          (r.factorial : ℝ≥0∞)

/-- A tuple can be rooted in the window with no loss beyond summing
its possible roots. Multiple sites or overlapping patterns only
overcount the same nonnegative term. -/
theorem firstTreePatternUnrootedTerm_le_roots {P X : Type*} {r : ℕ}
    (parent : Fin r → Fin (r+1)) (support : P → Finset X)
    (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (window : Finset X) (p : Fin (r+1) → P)
    (hroot : ∃ x ∈ window, x ∈ support (p 0)) :
    firstTreePatternUnrootedTerm parent support activity k p ≤
      ∑ x ∈ window, firstTreePatternParentTerm parent support activity k x p := by
  obtain ⟨x,hx,hpx⟩ := hroot
  have h := Finset.single_le_sum (fun y _ =>
    (bot_le : 0 ≤ firstTreePatternParentTerm parent support activity k y p)) hx
  simpa only [firstTreePatternParentTerm,hpx,ite_true,firstTreePatternUnrootedTerm] using h

/-- The full positive sum has exactly one free translation. No
convergence assumptions are needed for the nonnegative Fubini steps. -/
theorem firstTreeWindowPatternSeries_le_roots {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (window : Finset X)
    (hwindow : ∀ p, (support p).Nonempty ∧ support p ⊆ window) :
    firstTreeWindowPatternSeries support activity k ≤
      ∑ x ∈ window, firstTreePatternSeries support activity k x := by
  unfold firstTreeWindowPatternSeries firstTreePatternSeries
  calc
    _ ≤ ∑' r : ℕ,
        (∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∑' p : Fin (r+1) → P,
            ∑ x ∈ window, firstTreePatternParentTerm
              (firstTreeLabelledParent T) support activity k x p) /
                (r.factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.div_le_div_right
      apply ENNReal.tsum_le_tsum
      intro T
      apply ENNReal.tsum_le_tsum
      intro p
      obtain ⟨x,hx⟩ := (hwindow (p 0)).1
      exact firstTreePatternUnrootedTerm_le_roots _ support activity k window p
        ⟨x,(hwindow (p 0)).2 hx,hx⟩
    _ = _ := by
      simp_rw [div_eq_mul_inv,
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),Finset.sum_mul,
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- A uniform rooted bound gives the per-volume estimate asserted for
the constant term, before cancellation of any complex coefficients. -/
theorem firstTreeWindowPatternSeries_le_card_mul {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (window : Finset X)
    (hwindow : ∀ p, (support p).Nonempty ∧ support p ⊆ window)
    (δ : ℝ≥0∞) (hbound : ∀ x, firstTreePatternSeries support activity k x ≤ δ) :
    firstTreeWindowPatternSeries support activity k ≤ (window.card : ℝ≥0∞)*δ := by
  apply (firstTreeWindowPatternSeries_le_roots support activity k window hwindow).trans
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := window) (fun x _ => hbound x))

/-- A finite rooted sum implies a genuinely finite unrooted sum in
every finite input window. This will be used for actual cumulant series. -/
theorem firstTreeWindowPatternSeries_ne_top {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (window : Finset X)
    (hwindow : ∀ p, (support p).Nonempty ∧ support p ⊆ window)
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ x, firstTreePatternSeries support activity k x ≤ δ) :
    firstTreeWindowPatternSeries support activity k ≠ ∞ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hδ)
    (firstTreeWindowPatternSeries_le_card_mul support activity k window hwindow δ hbound)

end TiltedIsing.Impl.RG
