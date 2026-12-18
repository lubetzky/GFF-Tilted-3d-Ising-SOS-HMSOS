-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Output rooting of the all-order labelled pattern-tree series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. After marking an external input occurrence, the
whole logarithmic tree series is exactly the convolution of the
input-rooted tree series with the marked external leg. The identity
retains all original tree labels, input multiplicities and factorials.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Transport the root of a concrete labelled-tree order to a site
of its first actual input support. -/
theorem firstTreePatternRootedTuple_convolution {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (leg : X → ℝ≥0∞) :
    (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ x ∈ support (p 0), leg x) =
    ∑' x, (∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
      ∑' p : Fin (r+1) → P,
        firstTreePatternParentTerm (firstTreeLabelledParent T) support activity k x p) * leg x := by
  have hpoint (p : Fin (r+1) → P) :
      firstTreePatternTupleWeight support activity k p * ∑ x ∈ support (p 0), leg x =
      ∑' x, (∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        firstTreePatternParentTerm (firstTreeLabelledParent T) support activity k x p) * leg x := by
    rw [tsum_eq_sum (s := support (p 0)) (fun x hx => by
      simp [firstTreePatternParentTerm,hx])]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [firstTreePatternParentTerm,hx,ite_true,firstTreePatternTupleWeight,
      firstTreePatternUnrootedTerm]
  simp_rw [hpoint]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),tsum_fintype]

/-- Re-rooting one logarithmic order gives precisely the rooted order
factorial and one marked external convolution. -/
theorem firstTreePatternMarkedOrder_eq_convolution {P X : Type*} (r : ℕ)
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (leg : X → ℝ≥0∞) :
    (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x) / ((r+1).factorial : ℝ≥0∞) =
    ∑' x, ((∑' T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
      ∑' p : Fin (r+1) → P,
        firstTreePatternParentTerm (firstTreeLabelledParent T) support activity k x p) /
          (r.factorial : ℝ≥0∞)) * leg x := by
  rw [firstTreePatternMarkedInput_factorial (r := r) support activity k hk
      (fun p => ∑ x ∈ support p, leg x),
    firstTreePatternRootedTuple_convolution support activity k leg]
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  ac_rfl

/-- Exact all-order output-rooting identity. This is nonnegative
Fubini, valid before establishing finiteness of either side. -/
theorem firstTreePatternMarkedSeries_eq_convolution {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (leg : X → ℝ≥0∞) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x) / ((r+1).factorial : ℝ≥0∞)) =
    ∑' x, firstTreePatternSeries support activity k x * leg x := by
  simp_rw [firstTreePatternMarkedOrder_eq_convolution _ support activity k hk leg]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]
  rfl

/-- Uniform smallness of the actual rooted pattern-tree sum pays the
marked output leg with its weighted convolution norm, without a volume
factor or any smallness requirement on that norm. -/
theorem firstTreePatternMarkedSeries_bound {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (leg : X → ℝ≥0∞) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries support activity k x ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x) / ((r+1).factorial : ℝ≥0∞)) ≤
      δ * ∑' x, leg x := by
  rw [firstTreePatternMarkedSeries_eq_convolution support activity k hk leg]
  apply le_trans (ENNReal.tsum_le_tsum
    (fun x => mul_le_mul_of_nonneg_right (hrooted x) bot_le))
  exact ENNReal.tsum_mul_left.le

end TiltedIsing.Impl.RG
