-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesIncreasingBound
import Mathlib.Tactic

/-! # The child-factorial estimate for a whole support tree

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The degree moments are obtained from the same
positive exponential reserve at every input. The sum is over the
actual product of support activities and marked edge factors.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Every nonroot label contributes exactly once to a child count. -/
theorem firstTreeIncreasingChildren_sum (r : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < r, p i ≤ i) :
    (∑ i : Fin (r+1), firstTreeIncreasingChildren r p i.val) = r := by
  let q : Fin r → Fin (r+1) := fun j => ⟨p j.val, by have := hp j.val j.isLt; omega⟩
  have he (i : Fin (r+1)) : firstTreeIncreasingChildren r p i.val =
      firstTreeChildCount q i := by
    simp only [firstTreeIncreasingChildren, firstTreeChildCount, q, Fin.ext_iff]
  simp_rw [he]
  exact firstTreeChildCount_sum q

/-- Unscaled moment estimate, with a finite strictly positive reserve.
The factor `u⁻ᵈ` is well defined and is paid once per child. -/
theorem firstTreeSupportMoment_div_bound {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (u : ℝ) (hu : 0 < u) (δ : ℝ≥0∞)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) (d : ℕ) :
    (∑' S : {S : Finset X // x ∈ S}, b S.val * (S.val.card : ℝ≥0∞)^d) ≤
      (d.factorial : ℝ≥0∞)*δ / (ENNReal.ofReal u)^d := by
  have h0 : (ENNReal.ofReal u)^d ≠ 0 := pow_ne_zero _ (by simpa using hu)
  have ht : (ENNReal.ofReal u)^d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)).mpr
  simpa [ENNReal.ofReal_pow hu.le, mul_comm] using firstTreeSupportMoment_bound b u hu δ hb x d

/-- The full labelled-tree support sum has a product of actual child
factorials. Its other loss is one fixed factor per edge; there is no
factor depending superexponentially on the cumulant order. -/
theorem firstTreeIncreasingSum_factorial_bound {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) :
    (∑' S, firstTreeIncreasingTerm r p hp (fun _ => b) k x S) ≤
      δ*(G*δ/(ENNReal.ofReal u))^r *
        ∏ i : Fin (r+1), ((firstTreeIncreasingChildren r p i.val).factorial : ℝ≥0∞) := by
  have h := firstTreeIncreasingSum_moment_bound r p hp (fun _ => b) k
    (fun _ d => (d.factorial : ℝ≥0∞)*δ/(ENNReal.ofReal u)^d) G hrow
    (fun _ _ d y => firstTreeSupportMoment_div_bound b u hu δ hb y d) x
  apply h.trans_eq
  simp_rw [div_eq_mul_inv, ENNReal.inv_pow]
  simp_rw [Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, firstTreeIncreasingChildren_sum r p hp]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ, mul_pow, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

end TiltedIsing.Impl.RG
