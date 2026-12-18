-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSymmetry
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Global factorial count for labelled contraction trees

See the proof of Lemma 5.11 [`lem:rooted-tree`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A rooted tree on `r+1` labels
assigns a parent to each of its `r` nonroot labels. Relaxing the tree
condition gives all such functions. Even with the product of all child
factorials, their sum divided by `r!` grows at most as `4^r`.
This counts global labels; it is distinct from the local exponential
formula for independent children.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Number of children of a prescribed label in a parent assignment. -/
@[expose] noncomputable def firstTreeChildCount {V : Type*} [Fintype V]
    {r : ℕ} (p : Fin r → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun i => p i = v)).card

/-- Product of the child factorials over all vertex labels. The
assignment need not be acyclic, so it also provides an overcount. -/
@[expose] noncomputable def firstTreeChildFactorials {V : Type*} [Fintype V]
    {r : ℕ} (p : Fin r → V) : ℕ :=
  ∏ v, (firstTreeChildCount p v).factorial

theorem firstTreeChildCount_sum {V : Type*} [Fintype V]
    {r : ℕ} (p : Fin r → V) : (∑ v, firstTreeChildCount p v) = r := by
  simp only [firstTreeChildCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem firstTreeChildCount_cons {V : Type*} [Fintype V]
    {r : ℕ} (v w : V) (p : Fin r → V) :
    firstTreeChildCount (Fin.cons v p) w =
      firstTreeChildCount p w + if v = w then 1 else 0 := by
  simp only [firstTreeChildCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  omega

theorem firstTreeChildFactorials_cons {V : Type*} [Fintype V]
    {r : ℕ} (v : V) (p : Fin r → V) :
    firstTreeChildFactorials (Fin.cons v p) =
      (firstTreeChildCount p v + 1) * firstTreeChildFactorials p := by
  unfold firstTreeChildFactorials
  simp_rw [firstTreeChildCount_cons]
  calc
    _ = ∏ w : V, (if w = v then firstTreeChildCount p v + 1 else 1) *
        (firstTreeChildCount p w).factorial := by
      apply Finset.prod_congr rfl
      intro w _
      by_cases h : w = v
      · subst w; simp [Nat.factorial_succ]
      · simp [h, Ne.symm h]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Exact global count with every local child factorial retained.
The rising factorial includes all parent functions, even cyclic ones. -/
theorem firstTreeChildFactorials_sum {V : Type*} [Fintype V] (r : ℕ) :
    (∑ p : Fin r → V, firstTreeChildFactorials p) =
      (Fintype.card V).ascFactorial r := by
  induction r with
  | zero => simp [firstTreeChildFactorials, firstTreeChildCount]
  | succ r ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (r+1) => V)).sum_comp]
    simp only [Fintype.sum_prod_type]
    change (∑ v : V, ∑ p : Fin r → V,
      firstTreeChildFactorials (Fin.cons v p)) = _
    simp_rw [firstTreeChildFactorials_cons]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    simp only [Finset.sum_add_distrib, firstTreeChildCount_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, ih, Nat.ascFactorial_succ]
    ring

/-- After the rooted cumulant symmetry factor `1/r!`, the relaxed
labelled-tree count is a central binomial coefficient, at most `4^r`.
Thus arbitrary vertex degrees do not create a superexponential loss. -/
theorem firstTreeChildFactorials_rooted_bound (r : ℕ) :
    (∑ p : Fin r → Fin (r+1), firstTreeChildFactorials p) ≤
      r.factorial * 4^r := by
  rw [firstTreeChildFactorials_sum, Fintype.card_fin,
    Nat.ascFactorial_eq_factorial_mul_choose]
  apply Nat.mul_le_mul_left
  calc
    (r+r).choose r ≤ 2^(r+r) := Nat.choose_le_two_pow _ _
    _ = 4^r := by rw [← two_mul, pow_mul]; norm_num

/-- Real form of the global labelled count, with the actual rooted
cumulant factor explicitly divided out. -/
theorem firstTreeChildFactorials_rooted_div_bound (r : ℕ) :
    (∑ p : Fin r → Fin (r+1), (firstTreeChildFactorials p : ℝ)) /
        (r.factorial : ℝ) ≤ 4^r := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mpr
  have h := firstTreeChildFactorials_rooted_bound r
  exact_mod_cast (by simpa [mul_comm] using h)

end TiltedIsing.Impl.RG
