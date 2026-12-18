-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic

/-! # Coupling-order estimates for the tested scalar trace equation

The product of a tested quadratic scalar and the smoothed scalar
is bounded with a supremum in the first coupling order and a sum
in the second. This avoids a total variation norm on the first factor.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceUV_quadraticTraceProduct_order_le
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c y t : ℕ → A)
    (R : ℝ) (hR : 0 < R)
    (hstep : ∀ r : ℕ, ((r : ℝ)+1) • c (r+1) = t r + ∑ i ∈ Finset.range (r+1), c (r-i) * y i)
    (r : ℕ) :
    ‖c (r+1)‖ * R^(r+1) ≤
      R * (‖t r‖ * R^r + ∑ i ∈ Finset.range (r+1),
        (‖c (r-i)‖ * R^(r-i)) * (‖y i‖ * R^i)) := by
  have hn : ‖c (r+1)‖ ≤ ‖((r : ℝ)+1) • c (r+1)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) + 1)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  calc
    _ ≤ ‖((r : ℝ)+1) • c (r+1)‖ * R^(r+1) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ (‖t r‖ + ∑ i ∈ Finset.range (r+1), ‖c (r-i) * y i‖) * R^(r+1) := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)) (by positivity)
    _ ≤ (‖t r‖ + ∑ i ∈ Finset.range (r+1), ‖c (r-i)‖ * ‖y i‖) * R^(r+1) :=
      mul_le_mul_of_nonneg_right (add_le_add_right (Finset.sum_le_sum fun i _ => norm_mul_le _ _) _)
        (by positivity)
    _ = _ := by
      rw [pow_succ, ← mul_assoc, add_mul, mul_comm _ R, Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have hie : r-i+i = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      rw [← show R^(r-i) * R^i = R^r by rw [← pow_add, hie]]
      ring

/-- A linear trace and product recurrence gives an order-uniform
bound for a tested quadratic scalar on the coupling disc. Here the
factor with summed coefficients is the smoothed scalar. The argument
applies to a normed ring to accommodate a finite chirality matrix. -/
theorem referenceUV_quadraticTraceProduct_orders_of_recurrence
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c y t : ℕ → A)
    (R B T K : ℝ) (hR : 0 < R) (hK : 0 ≤ K)
    (hsmall : R * (T + K * B) ≤ K)
    (hzero : ‖c 0‖ ≤ K)
    (htrace : ∀ r, ‖t r‖ * R^r ≤ T)
    (hsmoothed : ∀ r, (∑ i ∈ Finset.range (r+1), ‖y i‖ * R^i) ≤ B)
    (hstep : ∀ r : ℕ, ((r : ℝ)+1) • c (r+1) = t r + ∑ i ∈ Finset.range (r+1), c (r-i) * y i) :
    ∀ r, ‖c r‖ * R^r ≤ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa
    | succ r =>
      refine (referenceUV_quadraticTraceProduct_order_le c y t R hR hstep r).trans ?_
      calc
        _ ≤ R * (T + ∑ i ∈ Finset.range (r+1), K * (‖y i‖ * R^i)) := by
          apply mul_le_mul_of_nonneg_left (add_le_add (htrace r) ?_) hR.le
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (ih (r-i) (by omega)) (by positivity)
        _ ≤ R * (T + K * B) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left (hsmoothed r) hK) _) hR.le
        _ ≤ K := hsmall

/-- Cutoff differences inherit the size of the free, trace, and
smoothed-scalar differences. The free term can use the tested
Taylor estimate, while the two other inputs admit variation bounds. -/
theorem referenceUV_quadraticTraceProduct_difference_of_recurrence
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (c c' y y' t t' : ℕ → A)
    (R B K E₀ Eᵧ Eₜ : ℝ) (hR : 0 < R) (hK : 0 ≤ K)
    (hE₀ : 0 ≤ E₀) (hEᵧ : 0 ≤ Eᵧ) (hEₜ : 0 ≤ Eₜ)
    (hsmall : R * B ≤ 1/2)
    (hzero : ‖c' 0 - c 0‖ ≤ E₀)
    (hc : ∀ r, ‖c r‖ * R^r ≤ K)
    (hy' : ∀ r, (∑ i ∈ Finset.range (r+1), ‖y' i‖ * R^i) ≤ B)
    (hy : ∀ r, (∑ i ∈ Finset.range (r+1), ‖y' i - y i‖ * R^i) ≤ Eᵧ)
    (ht : ∀ r, ‖t' r - t r‖ * R^r ≤ Eₜ)
    (hstep : ∀ r : ℕ, ((r : ℝ)+1) • c (r+1) =
      t r + ∑ i ∈ Finset.range (r+1), c (r-i) * y i)
    (hstep' : ∀ r : ℕ, ((r : ℝ)+1) • c' (r+1) =
      t' r + ∑ i ∈ Finset.range (r+1), c' (r-i) * y' i) :
    ∀ r, ‖c' r - c r‖ * R^r ≤ 2 * (E₀ + R * (Eₜ + K * Eᵧ)) := by
  let d := fun r => c' r - c r
  let s := fun r => t' r - t r + ∑ i ∈ Finset.range (r+1), c (r-i) * (y' i - y i)
  let C := 2 * (E₀ + R * (Eₜ + K * Eᵧ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrec (r : ℕ) : ((r : ℝ)+1) • d (r+1) =
      s r + ∑ i ∈ Finset.range (r+1), d (r-i) * y' i := by
    dsimp [d, s]
    rw [smul_sub, hstep, hstep']
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    abel
  have hs (r : ℕ) : ‖s r‖ * R^r ≤ Eₜ + K * Eᵧ := by
    calc
      _ ≤ ‖t' r - t r‖ * R^r +
          ∑ i ∈ Finset.range (r+1), ‖c (r-i) * (y' i - y i)‖ * R^r := by
        rw [← Finset.sum_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)) (by positivity)
      _ ≤ ‖t' r - t r‖ * R^r +
          ∑ i ∈ Finset.range (r+1), K * (‖y' i - y i‖ * R^i) := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro i hi
        have he : r-i+i = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        calc
          _ ≤ (‖c (r-i)‖ * ‖y' i - y i‖) * R^r :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
          _ = (‖c (r-i)‖ * R^(r-i)) * (‖y' i - y i‖ * R^i) := by
            rw [← show R^(r-i) * R^i = R^r by rw [← pow_add, he]] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hc (r-i)) (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact add_le_add (ht r) (mul_le_mul_of_nonneg_left (hy r) hK)
  have hCsmall : R * (Eₜ + K * Eᵧ + C * B) ≤ C := by
    have hbudget : R * B * C ≤ C/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hC]
    dsimp [C] at hbudget ⊢
    nlinarith only [hbudget, hE₀]
  exact referenceUV_quadraticTraceProduct_orders_of_recurrence d y' s R B
    (Eₜ + K * Eᵧ) C hR hC hCsmall
    (hzero.trans (by dsimp [C]; nlinarith [mul_nonneg hR.le (add_nonneg hEₜ (mul_nonneg hK hEᵧ))]))
    hs hy' hrec

end TiltedIsing.Impl.RG
