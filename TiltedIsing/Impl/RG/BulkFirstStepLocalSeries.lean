-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepRootBudget
public import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import Mathlib.Tactic

/-! # Local root budgets through the full labelled-tree sum

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The geometric ratio uses the uniform input budget,
whereas the prefactor uses the actual budget at the selected root.
This distinction preserves source cardinality in the constant term.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Local first-input budget for one original Wick tree. -/
theorem firstBulkWickSupportSum_localBudget_bound {X : Type*} [Countable X] {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees})
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ Δ : ℝ≥0∞)
    (hrow : ∀ y, (∑' z, k y z) ≤ G)
    (hb : ∀ y, (∑' T : {T : Finset X // y ∈ T},
      b T.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) T.val) ≤ δ)
    (x : X)
    (hx : (∑' T : {T : Finset X // x ∈ T},
      b T.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) T.val) ≤ Δ) :
    (∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) b k x T) ≤
      Δ*(G*δ/ENNReal.ofReal u)^r *
        (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞) := by
  obtain ⟨R⟩ := firstTreeWick_exists_relabelling S
  rw [firstTreeParentSupportSum_relabel _ R]
  convert firstBulkIncreasingSum_localBudget_bound r R.parent R.before b k u hu G δ Δ hrow hb x hx using 1
  rw [← firstTreeRelabelling_childFactorials _ R]
  simp only [Nat.cast_prod]

theorem firstBulkSupportOrder_localBudget_bound {X : Type*} [Countable X]
    (r : ℕ) (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ Δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X)
    (hx : (∑' T : {T : Finset X // x ∈ T},
      b T.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) T.val) ≤ Δ) :
    (∑' S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) b k x T) /
        (r.factorial : ℝ≥0∞) ≤ Δ*(4*(G*δ/(ENNReal.ofReal u)))^r := by
  let a := G*δ/(ENNReal.ofReal u)
  have hcount : (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) ≤
        (r.factorial : ℝ≥0∞)*4^r := by
    exact_mod_cast firstTreeWick_childFactorials_bound r
  have hf0 : (r.factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hft : (r.factorial : ℝ≥0∞) ≠ ∞ := by simp
  calc
    _ ≤ (∑' S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        Δ*a^r * (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) /
          (r.factorial : ℝ≥0∞) := by
      apply mul_le_mul_of_nonneg_right _ (bot_le : 0 ≤ (r.factorial : ℝ≥0∞)⁻¹)
      exact ENNReal.tsum_le_tsum
        (fun S => firstBulkWickSupportSum_localBudget_bound S b k u hu G δ Δ hrow hb x hx)
    _ = Δ*a^r * (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        (firstTreeChildFactorials (firstTreeLabelledParent S) : ℝ≥0∞)) /
          (r.factorial : ℝ≥0∞) := by rw [ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ Δ*a^r * ((r.factorial : ℝ≥0∞)*4^r) / (r.factorial : ℝ≥0∞) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcount (bot_le : 0 ≤ Δ*a^r)) (bot_le : 0 ≤ (r.factorial : ℝ≥0∞)⁻¹)
    _ = _ := by
      rw [div_eq_mul_inv, mul_pow]
      calc
        _ = (Δ*(4^r*a^r))*((r.factorial : ℝ≥0∞)*(r.factorial : ℝ≥0∞)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hf0 hft, mul_one]

/-- The entire series retains the local activity in its prefactor. -/
theorem firstBulkSupportSeries_localBudget_bound {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ Δ : ℝ≥0∞)
    (hrow : ∀ y, (∑' z, k y z) ≤ G)
    (hb : ∀ y, (∑' T : {T : Finset X // y ∈ T},
      b T.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) T.val) ≤ δ)
    (x : X)
    (hx : (∑' T : {T : Finset X // x ∈ T},
      b T.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) T.val) ≤ Δ) :
    firstTreeLabelledSupportSeries b k x ≤ Δ/(1-4*(G*δ/ENNReal.ofReal u)) := by
  apply (ENNReal.tsum_le_tsum
    (fun r => firstBulkSupportOrder_localBudget_bound r b k u hu G δ Δ hrow hb x hx)).trans_eq
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  simp only [div_eq_mul_inv]

/-- The same local-budget estimate on the original pattern carrier,
without discarding multiplicities of equal supports. -/
theorem firstBulkPatternSeries_localBudget_bound {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞) (Δ : X → ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' p, if x ∈ support p then activity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0) ≤ δ)
    (hlocal : ∀ x, (∑' p, if x ∈ support p then activity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0) ≤ Δ x)
    (x : X) :
    firstTreePatternSeries support activity k x ≤ Δ x/(1-4*(G*δ/ENNReal.ofReal u)) := by
  rw [firstTreePatternSeries_eq_supportSeries]
  apply firstBulkSupportSeries_localBudget_bound _ k u hu G δ (Δ x) hrow
  · intro y
    rw [firstTreeSupportActivity_rooted_sum]
    exact hb y
  · rw [firstTreeSupportActivity_rooted_sum]
    exact hlocal x

end TiltedIsing.Impl.RG
