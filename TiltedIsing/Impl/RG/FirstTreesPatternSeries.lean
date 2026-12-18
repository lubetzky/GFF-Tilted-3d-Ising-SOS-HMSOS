-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternFubini
import Mathlib.Tactic

/-! # All-order labelled tree sums on the original pattern carrier

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The sum ranges over actual input tuples and every
original labelled Wick tree, with the rooted factorial. Its equality
with the support series accounts exactly for all support fibres.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Full rooted labelled pattern-tree series, retaining the actual input
pattern tuple and the rooted exponential-series factor at each order. -/
noncomputable def firstTreePatternSeries {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' r : ℕ,
    (∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
      ∑' p : Fin (r+1) → P, firstTreePatternParentTerm
        (firstTreeLabelledParent T) support activity k x p) / (r.factorial : ℝ≥0∞)

/-- Exact identification with the labelled support series.
Patterns with equal supports remain distinct on the left. -/
theorem firstTreePatternSeries_eq_supportSeries {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (x : X) :
    firstTreePatternSeries support activity k x =
      firstTreeLabelledSupportSeries (firstTreeSupportActivity support activity) k x := by
  unfold firstTreePatternSeries firstTreeLabelledSupportSeries
  simp_rw [firstTreePatternParentTerm_tsum]

/-- The entire actual pattern-tree series has the geometric bound with
its exact rooted factorials. The fixed row norm need not be small. -/
theorem firstTreePatternSeries_bound {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ support p then
      activity p*TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p)
        else 0) ≤ δ) (x : X) :
    firstTreePatternSeries support activity k x ≤
      δ/(1-4*(G*δ/ENNReal.ofReal u)) := by
  rw [firstTreePatternSeries_eq_supportSeries]
  apply firstTreeLabelledSupportSeries_bound _ k u hu G δ hrow
  intro y
  rw [firstTreeSupportActivity_rooted_sum]
  exact hactivity y

/-- Small rooted activity and finite row norm give an actually finite
sum of all labelled pattern trees, not a default-valued real sum. -/
theorem firstTreePatternSeries_ne_top {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hδ : δ ≠ ∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ support p then
      activity p*TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p)
        else 0) ≤ δ)
    (hsmall : 4*(G*δ/ENNReal.ofReal u) < 1) (x : X) :
    firstTreePatternSeries support activity k x ≠ ∞ := by
  apply ne_top_of_le_ne_top _
    (firstTreePatternSeries_bound support activity k u hu G δ hrow hactivity x)
  apply ENNReal.div_ne_top hδ
  exact ne_of_gt (tsub_pos_iff_lt.mpr hsmall)

end TiltedIsing.Impl.RG
