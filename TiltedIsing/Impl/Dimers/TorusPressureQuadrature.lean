-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Quantitative tagged grid quadrature

The uniform-cell estimates here are the continuous-function part of the
logarithmic pressure Riemann sums (§5.1 [`sec:fat-determinant`]). They apply to every
choice of tags in the cells, including the half-cell seam shifts.
-/

public section

open Classical MeasureTheory
open scoped BigOperators Interval

namespace TiltedIsing.Impl.Dimers

/-- A cellwise modulus bounds the error of uniform tagged quadrature. -/
theorem uniformQuadrature_error_of_cell_bound (f : ℝ → ℝ) (hf : Continuous f)
    (m : ℕ) (hm : 0 < m) (tag : ℕ → ℝ) (ε : ℝ)
    (hcell : ∀ i < m, ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i : ℝ) + 1) / m),
      |f (tag i) - f x| ≤ ε) :
    |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, f (tag i)) - ∫ x in (0 : ℝ)..1, f x| ≤ ε := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (μ := volume) (a := fun i : ℕ => (i : ℝ) / m) (n := m)
    (fun i _ => (hf.intervalIntegrable _ _))
  simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hmR)] at hpart
  have heq : (m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, f (tag i)) - ∫ x in (0 : ℝ)..1, f x =
      ∑ i ∈ Finset.range m, ∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), f (tag i) - f x := by
    simp_rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    rw [Finset.sum_sub_distrib]
    have hsum : (∑ i ∈ Finset.range m, ((((i : ℝ) + 1) / m) - (i : ℝ) / m) * f (tag i)) =
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, f (tag i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    congr 1
    simpa only [Nat.cast_add, Nat.cast_one] using hpart.symm
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∑ i ∈ Finset.range m,
        ∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), f (tag i) - f x‖ ≤
      ∑ i ∈ Finset.range m,
        ‖∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), f (tag i) - f x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, ε / m := by
      apply Finset.sum_le_sum
      intro i hi
      have hab : (i : ℝ) / m ≤ ((i : ℝ) + 1) / m := by
        apply div_le_div_of_nonneg_right _ hmR.le
        linarith
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (i : ℝ) / m) (b := ((i : ℝ) + 1) / m)
        (f := fun x => f (tag i) - f x) (C := ε) (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hcell i (Finset.mem_range.mp hi) x (by
            rw [Set.uIoc_of_le hab] at hx
            exact ⟨hx.1.le, hx.2⟩))
      have hlen : |((i : ℝ) + 1) / m - (i : ℝ) / m| = (m : ℝ)⁻¹ := by
        have he : ((i : ℝ) + 1) / m - (i : ℝ) / m = (m : ℝ)⁻¹ := by ring
        rw [he, abs_of_pos (inv_pos.mpr hmR)]
      rw [hlen] at hbound
      simpa only [div_eq_mul_inv] using hbound
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

/-- A Lipschitz modulus gives O(1/m) quadrature error uniformly over all
cell tags. The offset τ=0 is periodic and τ=1/2 is antiperiodic. -/
theorem uniformQuadrature_lipschitz_error (f : ℝ → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hlip : ∀ x y, |f x - f y| ≤ C * |x - y|)
    (m : ℕ) (hm : 0 < m) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, f (((i : ℝ) + τ) / m)) -
      ∫ x in (0 : ℝ)..1, f x| ≤ C / m := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply uniformQuadrature_error_of_cell_bound f hf m hm _ (C / m)
  intro i _ x hx
  have htagL : (i : ℝ) / m ≤ ((i : ℝ) + τ) / m :=
    div_le_div_of_nonneg_right (by linarith [hτ.1]) hmR.le
  have htagR : ((i : ℝ) + τ) / m ≤ ((i : ℝ) + 1) / m :=
    div_le_div_of_nonneg_right (by linarith [hτ.2]) hmR.le
  have hlen : ((i : ℝ) + 1) / m - (i : ℝ) / m = 1 / (m : ℝ) := by ring
  have hdist : |((i : ℝ) + τ) / m - x| ≤ 1 / (m : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2]
  exact (hlip _ _).trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdist hC)

end TiltedIsing.Impl.Dimers
