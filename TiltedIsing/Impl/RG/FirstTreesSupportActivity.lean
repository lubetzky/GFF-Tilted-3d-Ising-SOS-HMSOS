-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Trees.RootedTree
import Mathlib.Tactic

/-! # Aggregate pattern activities on their actual supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Several distinct patterns may have the same support.
Their activities must be added before applying the rooted-support tree
lemma. The fibrewise identity below shows that doing so preserves exactly
the anchored activity sum, including its exponential support-size weight.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Activity of a support, summed over every input pattern with exactly
that support. Patterns sharing a support are retained with multiplicity. -/
@[expose] noncomputable def firstTreeSupportActivity {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (S : Finset X) : ℝ≥0∞ :=
  ∑' p : support ⁻¹' {S}, activity p

/-- Aggregating patterns on supports preserves the entire rooted
weighted activity sum. No injectivity of the support map is required. -/
theorem firstTreeSupportActivity_rooted_sum {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (weight : Finset X → ℝ≥0∞) (x : X) :
    (∑' S : {S : Finset X // x ∈ S},
      firstTreeSupportActivity support activity S.val * weight S.val) =
      ∑' p, if x ∈ support p then activity p * weight (support p) else 0 := by
  calc
    _ = ∑' S : Finset X, if x ∈ S then
        firstTreeSupportActivity support activity S * weight S else 0 := by
      convert tsum_subtype {S : Finset X | x ∈ S}
        (fun S => firstTreeSupportActivity support activity S * weight S) using 1
      · rfl
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = ∑' S : Finset X, ∑' p : support ⁻¹' {S},
        if x ∈ support p then activity p * weight (support p) else 0 := by
      apply tsum_congr
      intro S
      have hp (p : support ⁻¹' {S}) : support p = S := p.property
      by_cases hx : x ∈ S
      · simp only [hx, ite_true, firstTreeSupportActivity, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro p
        simp only [hp p, hx, ite_true]
      · simp only [hx, ite_false]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro p
        simp only [hp p, hx, ite_false]
    _ = _ := ENNReal.tsum_fiberwise
      (fun p => if x ∈ support p then activity p * weight (support p) else 0) support

/-- The rooted-tree estimate for pattern activities. The only scalar
premises are the usual anchored-activity and edge-sum conditions; pattern
to support multiplicities are handled by the proved fibrewise identity. -/
theorem firstTreePattern_bound_of_rooted {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x : X, ∑' y : X, k x y) (hfinite : G < ∞)
    (ha : ∀ x : X, (∑' p, if x ∈ support p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight u (support p) else 0) ≤ δ)
    (hsmall : G * δ ≤ u) (S : Finset X) :
    TiltedIsing.Impl.treeSum (firstTreeSupportActivity support activity) k S ≤
      firstTreeSupportActivity support activity S *
        TiltedIsing.Impl.rootedTreeExpWeight u S := by
  apply TiltedIsing.Impl.rootedTree_bound _ k G u δ hG hfinite _ hsmall S
  intro x
  rw [firstTreeSupportActivity_rooted_sum]
  exact ha x

end TiltedIsing.Impl.RG
