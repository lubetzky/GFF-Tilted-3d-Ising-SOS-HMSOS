-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # Retaining the activity at the first input

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Uniform control of every root loses the distinction
between the volume cost of an interaction and the cardinality cost of
a free edge source. These helpers retain the first input's rooted
activity while applying the uniform criterion only at its descendants.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Leaf elimination needs the root moment only at its prescribed
anchor; all other inputs use uniform rooted moments. -/
theorem firstBulkIncreasingSum_rootMoment_bound {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (c : ℕ → ℕ → ℝ≥0∞) (G : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (x : X)
    (hb : ∀ i ≤ r, ∀ d y, (i = 0 → y = x) →
      (∑' S : {S : Finset X // y ∈ S}, b i S.val * (S.val.card : ℝ≥0∞)^d) ≤ c i d)
    :
    (∑' S, firstTreeIncreasingTerm r p hp b k x S) ≤
      G^r * ∏ i : Fin (r+1), c i.val (firstTreeIncreasingChildren r p i.val) := by
  induction r generalizing b c with
  | zero =>
    have h := hb 0 (by omega) 0 x (fun _ => rfl)
    simp only [pow_zero, mul_one] at h
    rw [firstTreeRootedSum_indicator] at h
    rw [← (Equiv.funUnique (Fin 1) (Finset X)).symm.tsum_eq]
    simpa [firstTreeIncreasingTerm, firstTreeIncreasingChildren,
      Equiv.funUnique, Equiv.piUnique] using h
  | succ r ih =>
    let b' := Function.update b (p r) (fun T => b (p r) T * T.card)
    let c' := Function.update c (p r) (fun d => c (p r) (d+1))
    have hp' : ∀ i < r, p i ≤ i := fun i hi => hp i (by omega)
    have hb' : ∀ i ≤ r, ∀ d y, (i = 0 → y = x) →
        (∑' S : {S : Finset X // y ∈ S}, b' i S.val * (S.val.card : ℝ≥0∞)^d) ≤ c' i d := by
      intro i hi d y hy
      by_cases he : i = p r
      · subst i
        have h := hb (p r) (by have := hp r (by omega); omega) (d+1) y hy
        simpa [b', c', pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
      · simpa [b',c', Function.update_of_ne he] using hb i (by omega) d y hy
    have hleaf : ∀ y, (∑' T : {T : Finset X // y ∈ T}, b (r+1) T.val) ≤ c (r+1) 0 := by
      intro y
      simpa using hb (r+1) (by omega) 0 y (by intro h; omega)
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

/-- A site's own activity is paid once, at the first vertex; only
its descendants pay the uniform activity bound. -/
theorem firstBulkIncreasingSum_localBudget_bound {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (u : ℝ) (hu : 0 < u) (G δ Δ : ℝ≥0∞)
    (hrow : ∀ y, (∑' z, k y z) ≤ G)
    (hb : ∀ y, (∑' S : {S : Finset X // y ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X)
    (hx : (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ Δ) :
    (∑' S, firstTreeIncreasingTerm r p hp (fun _ => b) k x S) ≤
      Δ*(G*δ/ENNReal.ofReal u)^r *
        ∏ i : Fin (r+1), ((firstTreeIncreasingChildren r p i.val).factorial : ℝ≥0∞) := by
  have h := firstBulkIncreasingSum_rootMoment_bound r p hp (fun _ => b) k
    (fun i d => (d.factorial : ℝ≥0∞)*(if i = 0 then Δ else δ)/(ENNReal.ofReal u)^d)
    G hrow x (by
      intro i hi d y hy
      by_cases hi0 : i = 0
      · simp only [hi0,ite_true]
        rw [hy hi0]
        have h0 : (ENNReal.ofReal u)^d ≠ 0 := pow_ne_zero _ (by simpa using hu)
        have ht : (ENNReal.ofReal u)^d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        apply (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)).mpr
        rw [← ENNReal.ofReal_pow hu.le,← ENNReal.tsum_mul_right]
        calc
          _ ≤ ∑' S : {S : Finset X // x ∈ S}, (d.factorial : ℝ≥0∞)*
              (b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) := by
            apply ENNReal.tsum_le_tsum
            intro S
            have hh := mul_le_mul_of_nonneg_left (firstTreeSupportMoment_weight_le u hu d S.val) (bot_le : 0 ≤ b S.val)
            simpa [mul_assoc,mul_comm,mul_left_comm] using hh
          _ ≤ _ := by
            rw [ENNReal.tsum_mul_left]
            exact mul_le_mul_of_nonneg_left hx bot_le
      · simp only [hi0,ite_false]
        exact firstTreeSupportMoment_div_bound b u hu δ hb y d)
  apply h.trans_eq
  have hprod : (∏ i : Fin (r+1), (if i.val = 0 then Δ else δ)) = Δ*δ^r := by
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [div_eq_mul_inv,ENNReal.inv_pow,Finset.prod_mul_distrib]
  rw [hprod,Finset.prod_pow_eq_pow_sum,firstTreeIncreasingChildren_sum r p hp]
  simp_rw [mul_pow]
  simp only [mul_assoc,mul_comm,mul_left_comm]

end TiltedIsing.Impl.RG
