-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Multi-index convolution for the infrared reciprocal estimate

At the proof of Lemma 5.18 [`lem:infrared-covariance`] the rescaled shell denominators must be inverted in the
Gevrey-2 class. Grouping the two-coordinate Leibniz sum by total order reduces
the factorial estimate to its one-dimensional counterpart. This module proves
that grouping without imposing a derivative estimate as a source hypothesis.
-/

public section
namespace TiltedIsing.Impl.RG
open scoped BigOperators

/-- Vandermonde grouping of a two-coordinate Leibniz sum by total order. -/
theorem infraredJet_vandermonde (a b : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      (a.choose i : ℝ) * (b.choose j : ℝ) * f (i + j)) =
    ∑ k ∈ Finset.range (a + b + 1), ((a + b).choose k : ℝ) * f k := by
  classical
  let S := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  have hmap : ∀ p ∈ S, p.1 + p.2 ∈ Finset.range (a + b + 1) := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ =>
    (a.choose p.1 : ℝ) * (b.choose p.2 : ℝ) * f (p.1 + p.2))]
  change (∑ p ∈ S, (a.choose p.1 : ℝ) * (b.choose p.2 : ℝ) * f (p.1 + p.2)) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub : S.filter (fun p => p.1 + p.2 = k) ⊆ Finset.HasAntidiagonal.antidiagonal k := by
    intro p hp
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a.choose p.1 : ℝ) * (b.choose p.2 : ℝ) * f (p.1 + p.2) := by
      apply Finset.sum_subset hsub
      intro p hp hnot
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hout : a < p.1 ∨ b < p.2 := by
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hnot
        omega
      rcases hout with h | h <;> simp [Nat.choose_eq_zero_of_lt h]
    _ = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a.choose p.1 : ℝ) * (b.choose p.2 : ℝ)) * f k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    _ = ((a + b).choose k : ℝ) * f k := by
      congr 1
      exact_mod_cast (Nat.add_choose_eq a b k).symm

/-- The two-dimensional Gevrey factorial convolution is exactly the scalar
convolution at the total derivative order. In particular its constant does
not grow with the number of ways the order is split between the coordinates. -/
theorem infraredJet_factorialConvolution (a b : ℕ) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      (a.choose i : ℝ) * (b.choose j : ℝ) *
        (Nat.factorial (i + j) : ℝ) ^ 2 *
        (Nat.factorial (a + b - (i + j)) : ℝ) ^ 2) =
    ∑ k ∈ Finset.range (a + b + 1), ((a + b).choose k : ℝ) *
      (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (a + b - k) : ℝ) ^ 2 := by
  simpa only [mul_assoc] using infraredJet_vandermonde a b
    (fun k => (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (a + b - k) : ℝ) ^ 2)

/-- A coordinate split accounts for at most all splits of the total order. -/
theorem infraredJet_choose_mul_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (fun (p : ℕ × ℕ) _ => Nat.zero_le
    (a.choose p.1 * b.choose p.2))
    hmem

/-- A single two-coordinate Leibniz term is controlled by the total-order
factorial square. -/
theorem infraredJet_factorialTerm_le (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    (a.choose i : ℝ) * (b.choose j : ℝ) *
      (Nat.factorial (i + j) : ℝ) ^ 2 *
      (Nat.factorial (a + b - (i + j)) : ℝ) ^ 2 ≤
        (Nat.factorial (a + b) : ℝ) ^ 2 := by
  have hk : i + j ≤ a + b := Nat.add_le_add hi hj
  have hchoose : (a.choose i : ℝ) * (b.choose j : ℝ) ≤
      ((a + b).choose (i + j) : ℝ) := by
    exact_mod_cast infraredJet_choose_mul_le a b i j
  have heq : ((a + b).choose (i + j) : ℝ) *
      (Nat.factorial (i + j) : ℝ) *
      (Nat.factorial (a + b - (i + j)) : ℝ) =
      (Nat.factorial (a + b) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hfac : (Nat.factorial (i + j) : ℝ) *
      (Nat.factorial (a + b - (i + j)) : ℝ) ≤
      (Nat.factorial (a + b) : ℝ) := by
    have hpos : (1 : ℝ) ≤ ((a + b).choose (i + j) : ℝ) := by
      exact_mod_cast Nat.choose_pos hk
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Nat.factorial (i + j) : ℝ) by positivity)
      (show (0 : ℝ) ≤ (Nat.factorial (a + b - (i + j)) : ℝ) by positivity)]
  calc
    _ ≤ ((a + b).choose (i + j) : ℝ) *
        (Nat.factorial (i + j) : ℝ) ^ 2 *
        (Nat.factorial (a + b - (i + j)) : ℝ) ^ 2 := by gcongr
    _ = (Nat.factorial (a + b) : ℝ) *
        ((Nat.factorial (i + j) : ℝ) *
          (Nat.factorial (a + b - (i + j)) : ℝ)) := by
      rw [← heq]
      ring
    _ ≤ (Nat.factorial (a + b) : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hfac
        (show (0 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) by positivity)]

end TiltedIsing.Impl.RG
