-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesIncreasingSum
import Mathlib.Tactic

/-! # Independent rooted moments bound a whole labelled tree

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Successively summing the last leaf computes the
support-size moment required at each parent. Every moment is indexed
by the actual number of children of that vertex.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Number of children of the natural label `i`, among `r` nonroot
labels. Child `j+1` has parent `p j`. -/
@[expose] noncomputable def firstTreeIncreasingChildren (r : ℕ) (p : ℕ → ℕ)
    (i : ℕ) : ℕ := (Finset.univ.filter (fun j : Fin r => p j.val = i)).card

theorem firstTreeIncreasingChildren_succ (r : ℕ) (p : ℕ → ℕ) (i : ℕ) :
    firstTreeIncreasingChildren (r+1) p i =
      firstTreeIncreasingChildren r p i + if p r = i then 1 else 0 := by
  simp only [firstTreeIncreasingChildren, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

theorem firstTreeIncreasingChildren_last (r : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < r, p i ≤ i) : firstTreeIncreasingChildren r p r = 0 := by
  unfold firstTreeIncreasingChildren
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro j hj he
  have := hp j.val j.isLt
  omega

/-- The full infinite support sum for one labelled tree is bounded by
the product of the appropriate rooted moments and the edge row norms.
This is a theorem about the product summand, not a recursive definition
of that sum. -/
theorem firstTreeIncreasingSum_moment_bound {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (c : ℕ → ℕ → ℝ≥0∞) (G : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ i ≤ r, ∀ d x,
      (∑' S : {S : Finset X // x ∈ S}, b i S.val * (S.val.card : ℝ≥0∞)^d) ≤ c i d)
    (x : X) :
    (∑' S, firstTreeIncreasingTerm r p hp b k x S) ≤
      G^r * ∏ i : Fin (r+1), c i.val (firstTreeIncreasingChildren r p i.val) := by
  induction r generalizing b c with
  | zero =>
    have h := hb 0 (by omega) 0 x
    simp only [pow_zero, mul_one] at h
    rw [firstTreeRootedSum_indicator] at h
    rw [← (Equiv.funUnique (Fin 1) (Finset X)).symm.tsum_eq]
    simpa [firstTreeIncreasingTerm, firstTreeIncreasingChildren,
      Equiv.funUnique, Equiv.piUnique] using h
  | succ r ih =>
    let b' := Function.update b (p r) (fun T => b (p r) T * T.card)
    let c' := Function.update c (p r) (fun d => c (p r) (d+1))
    have hp' : ∀ i < r, p i ≤ i := fun i hi => hp i (by omega)
    have hb' : ∀ i ≤ r, ∀ d x,
        (∑' S : {S : Finset X // x ∈ S}, b' i S.val * (S.val.card : ℝ≥0∞)^d) ≤ c' i d := by
      intro i hi d y
      by_cases he : i = p r
      · subst i
        have h := hb (p r) (by have := hp r (by omega); omega) (d+1) y
        simpa [b', c', pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
      · simpa [b',c', Function.update_of_ne he] using hb i (by omega) d y
    have hleaf : ∀ y, (∑' T : {T : Finset X // y ∈ T}, b (r+1) T.val) ≤ c (r+1) 0 := by
      intro y
      simpa using hb (r+1) (by omega) 0 y
    have hih := ih hp' b' c' hb'
    have hprod : (∏ i : Fin (r+1), c' i.val (firstTreeIncreasingChildren r p i.val)) *
        c (r+1) 0 =
        ∏ i : Fin (r+2), c i.val (firstTreeIncreasingChildren (r+1) p i.val) := by
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,
        firstTreeIncreasingChildren_last (r+1) p hp]
      apply congrArg (fun a => a*c (r+1) 0)
      apply Finset.prod_congr rfl
      intro i hi
      rw [firstTreeIncreasingChildren_succ]
      by_cases he : i.val = p r
      · simp [c', he]
      · simp [c', Function.update_of_ne he, Ne.symm he]
    calc
      _ ≤ (∑' S, firstTreeIncreasingTerm r p hp' b' k x S) * (G*c (r+1) 0) :=
        firstTreeIncreasingSum_leaf_bound r p hp b k x G (c (r+1) 0) hrow hleaf
      _ ≤ (G^r * ∏ i : Fin (r+1), c' i.val (firstTreeIncreasingChildren r p i.val)) *
          (G*c (r+1) 0) := mul_le_mul_of_nonneg_right hih (bot_le : 0 ≤ G*c (r+1) 0)
      _ = _ := by rw [pow_succ, ← hprod]; ac_rfl

end TiltedIsing.Impl.RG
