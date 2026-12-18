-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # Counting grid points in a strip

The logarithmic torus-pressure Riemann sums need control near the two simple
zeros (§5.1 [`sec:fat-determinant`]). A one-dimensional strip count, together with the
assumed c/m zero separation, suffices for a coarse reciprocal-sum estimate.
-/

public section

open Classical

namespace TiltedIsing.Impl.Dimers

/-- Distinct integer points in a real interval number at most its length
plus one. This formulation is independent of floor endpoint conventions. -/
theorem natFinset_card_le_real_interval (S : Finset ℕ) (u v : ℝ) (huv : u ≤ v)
    (hS : ∀ i ∈ S, u ≤ (i : ℝ) ∧ (i : ℝ) ≤ v) :
    (S.card : ℝ) ≤ v - u + 1 := by
  by_cases hne : S.Nonempty
  · have hmin := S.min'_mem hne
    have hmax := S.max'_mem hne
    have horder : S.min' hne ≤ S.max' hne := S.min'_le _ hmax
    have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    rw [Nat.card_Icc, Nat.cast_sub (by omega)] at hc
    push_cast at hc
    linarith [(hS _ hmin).1, (hS _ hmax).2]
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hzero, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Number of equally spaced grid abscissae in a strip of half-width r.
The estimate is uniform in the grid offset, location of the strip, and m. -/
theorem uniformGrid_strip_card_le (m : ℕ) (offset h center r : ℝ)
    (hh : 0 < h) (hr : 0 ≤ r) :
    (((Finset.range m).filter (fun i : ℕ => |offset + h * (i : ℝ) - center| ≤ r)).card : ℝ) ≤
      2 * r / h + 1 := by
  let S : Finset ℕ := (Finset.range m).filter (fun i : ℕ => |offset + h * (i : ℝ) - center| ≤ r)
  have huv : (center - r - offset) / h ≤ (center + r - offset) / h := by
    apply div_le_div_of_nonneg_right _ hh.le
    linarith
  have hcount := natFinset_card_le_real_interval S
    ((center - r - offset) / h) ((center + r - offset) / h) huv (by
      intro i hi
      have hi' := (abs_le.mp (Finset.mem_filter.mp hi).2)
      constructor
      · apply (div_le_iff₀ hh).mpr
        linarith
      · apply (le_div_iff₀ hh).mpr
        linarith)
  have he : (center + r - offset) / h - (center - r - offset) / h + 1 = 2 * r / h + 1 := by
    ring
  rw [he] at hcount
  exact hcount

/-- A coarse reciprocal-distance sum bound for a separated square grid.
Only a strip count in one coordinate is needed. Taking r of order m^(-1/2)
gives a normalized bound of order sqrt(m), sufficient when the logarithmic
truncation level grows faster than sqrt(m) and slower than m. -/
theorem uniformGrid_reciprocalSum_le_of_separation
    (m : ℕ) (hm : 0 < m) (offset h center c r : ℝ)
    (hh : 0 < h) (hc : 0 < c) (hr : 0 < r) (d : ℕ → ℕ → ℝ)
    (hsep : ∀ i < m, ∀ j < m, c / m ≤ d i j)
    (hcoord : ∀ i < m, ∀ j < m, |offset + h * (i : ℝ) - center| ≤ d i j) :
    ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (d i j)⁻¹) ≤
      (2 * r / h + 1) / c + 1 / r := by
  classical
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let S : Finset ℕ := (Finset.range m).filter (fun i : ℕ => |offset + h * (i : ℝ) - center| ≤ r)
  have hpoint (i : ℕ) (hi : i ∈ Finset.range m) (j : ℕ) (hj : j ∈ Finset.range m) :
      (d i j)⁻¹ ≤ (if i ∈ S then (m : ℝ) / c else 0) + 1 / r := by
    have hdpos : 0 < d i j := (div_pos hc hmR).trans_le
      (hsep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      have hinv := one_div_le_one_div_of_le (div_pos hc hmR)
        (hsep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
      have hb : (d i j)⁻¹ ≤ (m : ℝ) / c := by
        simpa [one_div, inv_div] using hinv
      exact hb.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hiS, zero_add]
      have hnot : ¬ |offset + h * (i : ℝ) - center| ≤ r := by
        intro he
        exact hiS (Finset.mem_filter.mpr ⟨hi, he⟩)
      have hdr : r ≤ d i j := (le_of_lt (lt_of_not_ge hnot)).trans
        (hcoord i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
      simpa only [one_div] using one_div_le_one_div_of_le hr hdr
  have hsum :
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (d i j)⁻¹) ≤
        (m : ℝ) * ((S.card : ℝ) * ((m : ℝ) / c) + (m : ℝ) / r) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          ((if i ∈ S then (m : ℝ) / c else 0) + 1 / r) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpoint i hi j hj))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have hs : (∑ i ∈ Finset.range m, if i ∈ S then (m : ℝ) / c else 0) =
            (S.card : ℝ) * ((m : ℝ) / c) := by
          rw [← Finset.sum_filter]
          have he : (Finset.range m).filter (fun i => i ∈ S) = S :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
          rw [he, Finset.sum_const, nsmul_eq_mul]
        rw [hs]
        ring
  have hscale := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹)
  have he : ((m : ℝ) ^ 2)⁻¹ *
      ((m : ℝ) * ((S.card : ℝ) * ((m : ℝ) / c) + (m : ℝ) / r)) =
      (S.card : ℝ) / c + 1 / r := by
    field_simp
  rw [he] at hscale
  apply hscale.trans
  exact add_le_add
    (div_le_div_of_nonneg_right (uniformGrid_strip_card_le m offset h center r hh hr.le) hc.le)
    (le_refl (1 / r))

end TiltedIsing.Impl.Dimers
