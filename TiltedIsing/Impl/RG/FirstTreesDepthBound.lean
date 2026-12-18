-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesDepthSeries
public import TiltedIsing.Impl.RG.FirstTreesCriterion
import Mathlib.Tactic

/-! # Summability of the explicit marked-tree comparison series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The kernel row norm is fixed before the input activity
is made small. These results concern the explicit tree majorant; the
global labelled-cumulant comparison is a separate proof obligation.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl Lozenge

/-- The child attachment sum is finite under the rooted activity
criterion. This proves the finiteness needed for the factorial-series
identity rather than adding it to the actual input hypotheses. -/
theorem firstTreeChildWeight_le_of_criterion {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x, ∑' y, k x y) (hGfinite : G < ∞)
    (hb : ∀ x, (∑' S : {S : Finset V // x ∈ S},
      b S.val * rootedTreeExpWeight u S.val) ≤ δ)
    (hGu : G*δ ≤ u) (h : ℕ) (x : V) :
    rootedTreeChildWeight k (treeSumHeight b k h) x ≤ u := by
  have hh := rootedTree_bound_height b k G u δ hG hGfinite hb hGu h
  have hchildren (y : V) :
      (∑' S : {S : Finset V // y ∈ S}, treeSumHeight b k h S.val) ≤ δ :=
    (ENNReal.tsum_le_tsum (fun S : {S : Finset V // y ∈ S} => hh S.val)).trans (hb y)
  calc
    rootedTreeChildWeight k (treeSumHeight b k h) x ≤ ∑' y, k x y * δ := by
      exact ENNReal.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hchildren y) (bot_le : 0 ≤ k x y))
    _ = (∑' y, k x y)*δ := ENNReal.tsum_mul_right
    _ ≤ G*δ := mul_le_mul_of_nonneg_right (by rw [hG]; exact le_iSup (fun x => ∑' y, k x y) x) (bot_le : 0 ≤ δ)
    _ ≤ u := hGu

/-- Explicit marked trees, including all child choices and all local
factorials, sum to the existing recursion under the rooted criterion. -/
theorem firstTreeDepthTerm_sum_of_criterion {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x, ∑' y, k x y) (hGfinite : G < ∞) (hu : u ≠ ∞)
    (hb : ∀ x, (∑' S : {S : Finset V // x ∈ S},
      b S.val * rootedTreeExpWeight u S.val) ≤ δ)
    (hGu : G*δ ≤ u) (h : ℕ) (S : Finset V) :
    (∑' t : FirstTreeDepthCarrier V h S, firstTreeDepthTerm b k h S t) =
      treeSumHeight b k h S := by
  apply firstTreeDepthTerm_sum b k
  intro h S
  have hle : (∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k h) x) ≤
      ∑ _x ∈ S, u := Finset.sum_le_sum (fun x _ =>
    firstTreeChildWeight_le_of_criterion b k G u δ hG hGfinite hb hGu h x)
  exact ne_top_of_le_ne_top (by simpa using ENNReal.mul_ne_top (by simp : (S.card : ℝ≥0∞) ≠ ∞) hu) hle

/-- The positive sum over all root supports containing a prescribed
anchor, with arbitrary finite-height marked subtrees, is bounded by the
same small anchored activity. -/
theorem firstTreeDepthSeries_anchored_bound {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x, ∑' y, k x y) (hGfinite : G < ∞) (hu : u ≠ ∞)
    (hb : ∀ x, (∑' S : {S : Finset V // x ∈ S},
      b S.val * rootedTreeExpWeight u S.val) ≤ δ)
    (hGu : G*δ ≤ u) (x : V) :
    (∑' S : {S : Finset V // x ∈ S},
      ⨆ h, ∑' t : FirstTreeDepthCarrier V h S.val, firstTreeDepthTerm b k h S.val t) ≤ δ := by
  simp_rw [firstTreeDepthTerm_sum_of_criterion b k G u δ hG hGfinite hu hb hGu]
  exact (ENNReal.tsum_le_tsum (fun S : {S : Finset V // x ∈ S} => rootedTree_bound b k G u δ hG hGfinite hb hGu S.val)).trans (hb x)

end TiltedIsing.Impl.RG
