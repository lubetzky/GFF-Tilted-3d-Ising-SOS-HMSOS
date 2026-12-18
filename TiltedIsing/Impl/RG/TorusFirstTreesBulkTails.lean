-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Size and order tails for the rooted torus series

The same support-tree sum pays the absolute tail after reserving a
positive size exponent (the proof of Theorem 5.15 [`thm:torus-first-step`]). A large input, or a large
number of nonempty inputs, forces a large total input size.
-/

@[expose] public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- An exponential size reserve factors out of the complete labelled support tuple. -/
theorem torusFirstTrees_tupleSize_reweight {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (s : ℝ) (p : Fin (r+1) → P) :
    firstTreePatternTupleWeight support
      (fun P => ENNReal.ofReal (Real.exp (s * (support P).card)) * activity P) k p =
      ENNReal.ofReal (Real.exp (s * ∑ i, ((support (p i)).card : ℝ))) *
        firstTreePatternTupleWeight support activity k p := by
  unfold firstTreePatternTupleWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold firstTreePatternUnrootedTerm
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, ← Finset.mul_sum, mul_assoc]

/-- A nonnegative reserve increases every tuple weight. -/
theorem torusFirstTrees_tupleWeight_le_sizeReserve {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (η : ℝ) (hη : 0 ≤ η) (p : Fin (r+1) → P) :
    firstTreePatternTupleWeight support activity k p ≤
      firstTreePatternTupleWeight support
        (fun P => ENNReal.ofReal (Real.exp (η * (support P).card)) * activity P) k p := by
  rw [torusFirstTrees_tupleSize_reweight]
  have hsum : 0 ≤ ∑ i, ((support (p i)).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact le_mul_of_one_le_left' (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hη hsum)))

/-- For a tail whose tuple has total input size at least M, use the
reserved activity in the rooted sum and gain an exponential in M.
The bound uses the same symmetry factors and pinned-leg row as the
untruncated series. -/
theorem torusFirstTrees_sizeTail_le_of_reservedRooted {P X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (leg : X → ℝ≥0∞)
    (s M : ℝ) (hs : 0 ≤ s) (δ : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries support
      (fun P => ENNReal.ofReal (Real.exp (s * (support P).card)) * activity P) k x ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P,
      if M ≤ ∑ i, ((support (p i)).card : ℝ) then
        firstTreePatternTupleWeight support activity k p * ∑ i, ∑ x ∈ support (p i), leg x
      else 0) / ((r+1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp (-s * M)) * (δ * ∑' x, leg x) := by
  let aP P := ENNReal.ofReal (Real.exp (s * (support P).card)) * activity P
  let c := ENNReal.ofReal (Real.exp (-s * M))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (firstTreePatternMarkedSeries_bound support aP k hk leg δ hroot) bot_le)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  simp only [div_eq_mul_inv, ← mul_assoc, ← ENNReal.tsum_mul_left]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.tsum_le_tsum
  intro p
  split_ifs with h
  · have hfactor : 1 ≤ c *
      ENNReal.ofReal (Real.exp (s * ∑ i, ((support (p i)).card : ℝ))) := by
      unfold c
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
        rw [neg_mul, ← sub_eq_neg_add, ← mul_sub]
        exact mul_nonneg hs (sub_nonneg.mpr h)))
    rw [torusFirstTrees_tupleSize_reweight, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left' hfactor) bot_le
  · exact bot_le

end TiltedIsing.Impl.RG
