-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesParentBound
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Absolute support summation over every labelled tree and order

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The tree summand is the original product of support
activities and endpoint sums. The `1/r!` factor is retained globally.
The bound follows from leaf elimination and the proved global
child-factorial count. A sufficiently small activity makes the
resulting geometric series finite for any fixed finite kernel norm.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Entire rooted support series, retaining all labelled Wick trees,
all support assignments and the exact rooted cumulant factorial. -/
@[expose] noncomputable def firstTreeLabelledSupportSeries {X : Type*}
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' r : ℕ,
    (∑' S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) b k x T) /
        (r.factorial : ℝ≥0∞)

/-- One rooted cumulant order is bounded geometrically after summing
every support assignment and every labelled spanning tree. -/
theorem firstTreeLabelledSupportOrder_bound {X : Type*} [Countable X]
    (r : ℕ) (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) :
    (∑' S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) b k x T) /
        (r.factorial : ℝ≥0∞) ≤ δ*(4*(G*δ/(ENNReal.ofReal u)))^r := by
  let a := G*δ/(ENNReal.ofReal u)
  have hcount : (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) ≤
        (r.factorial : ℝ≥0∞)*4^r := by
    exact_mod_cast firstTreeWick_childFactorials_bound r
  have hf0 : (r.factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hft : (r.factorial : ℝ≥0∞) ≠ ∞ := by simp
  calc
    _ ≤ (∑' S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        δ*a^r * (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) /
          (r.factorial : ℝ≥0∞) := by
      apply mul_le_mul_of_nonneg_right _ (bot_le : 0 ≤ (r.factorial : ℝ≥0∞)⁻¹)
      exact ENNReal.tsum_le_tsum
        (fun S => firstTreeWickSupportSum_factorial_bound S b k u hu G δ hrow hb x)
    _ = δ*a^r * (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) /
          (r.factorial : ℝ≥0∞) := by rw [ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ δ*a^r * ((r.factorial : ℝ≥0∞)*4^r) / (r.factorial : ℝ≥0∞) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcount (bot_le : 0 ≤ δ*a^r)) (bot_le : 0 ≤ (r.factorial : ℝ≥0∞)⁻¹)
    _ = _ := by
      rw [div_eq_mul_inv, mul_pow]
      calc
        _ = (δ*(4^r*a^r))*((r.factorial : ℝ≥0∞)*(r.factorial : ℝ≥0∞)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hf0 hft, mul_one]

/-- Global tree summation with a geometric bound. This is a theorem
about all original labelled support products, rather than the
previously defined height recursion. -/
theorem firstTreeLabelledSupportSeries_bound {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) :
    firstTreeLabelledSupportSeries b k x ≤ δ/(1-4*(G*δ/(ENNReal.ofReal u))) := by
  apply (ENNReal.tsum_le_tsum
    (fun r => firstTreeLabelledSupportOrder_bound r b k u hu G δ hrow hb x)).trans_eq
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  simp only [div_eq_mul_inv]

end TiltedIsing.Impl.RG
