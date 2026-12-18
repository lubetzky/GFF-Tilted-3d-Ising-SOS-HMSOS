-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Size reserve for the choice of the marked residual pair -/

public section

namespace TiltedIsing.Impl.Transfer

/-- Choosing the marked residual row and column costs a quadratic factor
in the number of residual pairs. A positive size reserve absorbs that cost.
The surviving Gram budgets stay slotwise, with budget one allowed for
interior columns (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_residualCofactorMass_le_of_sizeReserve
    {V : Type*} [Fintype V] {k : ℕ} (R B : Fin (k + 1) → ℝ)
    (hR : ∀ i, 1 ≤ R i) (hB : ∀ j, 1 ≤ B j)
    (size : V → ℝ) (hsize : (k + 1 : ℝ) ≤ ∑ v, size v)
    (η : ℝ) (hη : 0 < η) :
    (∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
      ((∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l))) ≤
      (2 / η ^ 2) * (∏ v, Real.exp (η * size v)) *
        ((∏ i, R i) * ∏ j, B j) := by
  let G := (∏ i, R i) * ∏ j, B j
  have hR₀ i := zero_le_one.trans (hR i)
  have hB₀ j := zero_le_one.trans (hB j)
  have hG : 0 ≤ G :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hR₀ i) (Finset.prod_nonneg fun j _ => hB₀ j)
  have hterm (i j : Fin (k + 1)) :
      ((∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)) ≤ G := by
    apply mul_le_mul _ _ (Finset.prod_nonneg fun l _ => hB₀ (j.succAbove l))
      (Finset.prod_nonneg fun i _ => hR₀ i)
    · rw [Fin.prod_univ_succAbove R i]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun l _ => hR₀ (i.succAbove l)) (hR i)
    · rw [Fin.prod_univ_succAbove B j]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun l _ => hB₀ (j.succAbove l)) (hB j)
  let S := ∑ v, size v
  have hS : 0 ≤ S := (by positivity : (0 : ℝ) ≤ k + 1).trans hsize
  have hexp := Real.pow_div_factorial_le_exp (η * S) (show 0 ≤ η * S by positivity) 2
  have hsquare : (η * S) ^ 2 ≤ Real.exp (η * S) * 2 := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < (Nat.factorial 2 : ℝ))).1 hexp
    simpa [Nat.factorial] using h
  have hpenalty : (k + 1 : ℝ) ^ 2 ≤ (2 / η ^ 2) * (∏ v, Real.exp (η * size v)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hη)).2
    change (k + 1 : ℝ) ^ 2 * η ^ 2 ≤ 2 * Real.exp (η * S)
    calc
      _ ≤ S ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hsize 2) (sq_nonneg η)
      _ = (η * S) ^ 2 := by rw [mul_pow, mul_comm]
      _ ≤ _ := by rw [mul_comm (2 : ℝ)]; exact hsquare
  calc
    _ ≤ ∑ _j : Fin (k + 1), ∑ _i : Fin (k + 1), G :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm i j
    _ = (k + 1 : ℝ) ^ 2 * G := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpenalty hG

end TiltedIsing.Impl.Transfer
