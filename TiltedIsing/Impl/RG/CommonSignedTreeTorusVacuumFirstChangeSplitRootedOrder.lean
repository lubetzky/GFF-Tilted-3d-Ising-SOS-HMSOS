-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Fixed-order bounds for the spatially reserved root sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Classical ENNReal

/-- Bound a full positive vacuum tuple sum with a root at its assigned
source vertex. The actual logarithmic factorial pays for rooting,
leaving the usual labelled-tree branching ratio. This applies to both
the planar and the finite torus support and preserves the unary order. -/
theorem vacuumTreeSplit_fixedOwner_rootedOrder_le
    {P X : Type*} [Countable X] [DecidableEq X] (r : ℕ) (owner : Fin (r+1))
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (line : X → X → ℝ≥0∞) (hsymm : ∀ x y, line x y = line y x)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hline : ∀ x, (∑' y, line x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ support p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p)
      else 0) ≤ δ) (x : X) :
    (∑' p : Fin (r+1) → P,
      firstTreePatternTupleWeight support activity line p / ((r+1).factorial : ℝ≥0∞) *
        (if x ∈ support (p owner) then 1 else 0)) ≤ δ * (4*(G*δ/ENNReal.ofReal u))^r := by
  let leg (y : X) : ℝ≥0∞ := if y = x then 1 else 0
  have hleg (S : Finset X) : (∑ y ∈ S, leg y) = if x ∈ S then 1 else 0 := by
    dsimp only [leg]
    rw [Finset.sum_ite_eq']
  have hroot (p : Fin (r+1) → P) :
      (if x ∈ support (p owner) then (1 : ℝ≥0∞) else 0) ≤
        ∑ i, ∑ y ∈ support (p i), leg y := by
    rw [← hleg]
    exact Finset.single_le_sum (fun i _ => bot_le (a := ∑ y ∈ support (p i), leg y))
      (Finset.mem_univ owner)
  calc
    _ ≤ (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity line p *
        ∑ i, ∑ y ∈ support (p i), leg y) / ((r+1).factorial : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]
      rw [← ENNReal.tsum_mul_right]
      apply ENNReal.tsum_le_tsum
      intro p
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hroot p) bot_le) bot_le
    _ = (∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∑' p : Fin (r+1) → P,
          firstTreePatternParentTerm (firstTreeLabelledParent T) support activity line x p) /
            (r.factorial : ℝ≥0∞) := by
      rw [firstTreePatternMarkedOrder_eq_convolution r support activity line hsymm leg]
      rw [tsum_eq_single x (fun y hy => by simp [leg, hy])]
      simp [leg]
    _ ≤ _ := by
      simp_rw [firstTreePatternParentTerm_tsum]
      apply firstTreeLabelledSupportOrder_bound r _ line u hu G δ hline _ x
      intro y
      rw [firstTreeSupportActivity_rooted_sum]
      refine (le_of_eq (tsum_congr ?_)).trans (hactivity y)
      intro p
      by_cases hp : y ∈ support p <;> simp [hp]

end TiltedIsing.Impl.RG.Packet3

