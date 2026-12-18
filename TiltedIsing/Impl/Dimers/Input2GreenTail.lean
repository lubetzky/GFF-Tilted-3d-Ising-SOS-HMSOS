-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureGoodGrid

import Mathlib.Tactic

/-!
# Reciprocal-distance sums near a root on a tagged grid

Stage E of the proof of the weighted bulk local statistics input needs the sharp estimate
`m⁻² ∑_{d_{ij} < ρ} d_{ij}⁻¹ ≤ C (ρ + 1/m)` for the tagged `m × m` momentum grid separated from a
root `z` by `c / m`, where `d_{ij}` is the distance from the grid point to `z`. The estimate
`pressureTaggedGrid_reciprocalSymbolSum_le` of the pressure limit is of order `√m` only.

The proof factorizes `1/d ≤ (max(|u|, s) · max(|v|, s))^{-1/2}` with `s = c/m`, where `u`, `v` are
the coordinates of the displacement to `z` and `d` its Euclidean norm (so `d` dominates `|u|`, `|v|`
and `s`). The double sum is then a product of two one-dimensional sums of `(max(|u_i|, s))^{-1/2}`
over an arithmetic progression, and the one-dimensional sum is bounded by induction on the
farthest point.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Dimers

open RG

/-- Elementary inequality behind the telescoping: for `n ≥ 1`, `(√(n/2))⁻¹ ≤ 6 (√(n+1) - √n)`. -/
theorem inv_sqrt_half_le_six_mul_sqrt_succ_sub_sqrt (n : ℝ) (hn : 1 ≤ n) :
    (Real.sqrt (n / 2))⁻¹ ≤ 6 * (Real.sqrt (n + 1) - Real.sqrt n) := by
  have hn0 : 0 ≤ n := by linarith
  have hx := Real.sq_sqrt hn0
  have hy := Real.sq_sqrt (by linarith : 0 ≤ n + 1)
  have hz := Real.sq_sqrt (by linarith : 0 ≤ n / 2)
  set x := Real.sqrt n with hxdef
  set y := Real.sqrt (n + 1) with hydef
  set z := Real.sqrt (n / 2) with hzdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hxy : x < y := by
    rw [hxdef, hydef]
    exact Real.sqrt_lt_sqrt hn0 (by linarith)
  have hprod : (y - x) * (y + x) = 1 := by nlinarith
  have hsum : x + y ≤ 6 * z := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (x - y), mul_nonneg hx0 hy0]
  rw [inv_eq_one_div, div_le_iff₀ hz0]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxy.le)]

/-- One-dimensional sum of `(√max(|o + h i|, s))⁻¹` over any finite set of indices of the
progression `o + h i`: a term at the minimum scale `s` plus `6 h^{-1/2} √(#S)`. -/
theorem sum_inv_sqrt_max_le (o h s : ℝ) (hh : 0 < h) (hs : 0 < s) (S : Finset ℕ) :
    ∑ i ∈ S, (Real.sqrt (max |o + h * (i : ℝ)| s))⁻¹ ≤
      (Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (S.card : ℝ) := by
  have hs0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hh0 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  induction S using Finset.induction_on_max_value (fun i : ℕ => |o + h * (i : ℝ)|) with
  | empty => simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero,
      add_zero]; positivity
  | insert a T haT hmax ih =>
    rw [Finset.sum_insert haT, Finset.card_insert_of_notMem haT]
    set D := |o + h * (a : ℝ)| with hD
    have hterm0 : (Real.sqrt (max D s))⁻¹ ≤ (Real.sqrt s)⁻¹ :=
      inv_anti₀ hs0 (Real.sqrt_le_sqrt (le_max_right _ _))
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT
      simp only [Finset.sum_empty, Finset.card_empty, zero_add, Nat.cast_one, Real.sqrt_one,
        mul_one]
      have : 0 ≤ 6 * (Real.sqrt h)⁻¹ := by positivity
      linarith
    · set n : ℝ := (T.card : ℝ) with hn
      have hn1 : 1 ≤ n := by
        rw [hn]; exact_mod_cast Finset.card_pos.mpr hT
      -- the points of `insert a T` lie in an interval of length `2 D / h`
      have hcard : ((insert a T).card : ℝ) ≤ 2 * D / h + 1 := by
        have key := natFinset_card_le_real_interval (insert a T) ((-D - o) / h) ((D - o) / h)
          (by
            apply div_le_div_of_nonneg_right _ hh.le
            have : 0 ≤ D := abs_nonneg _
            linarith)
          (by
            intro i hi
            have hiD : |o + h * (i : ℝ)| ≤ D := by
              rcases Finset.mem_insert.mp hi with rfl | hiT
              · exact le_refl _
              · exact hmax i hiT
            have hab := abs_le.mp hiD
            constructor
            · rw [div_le_iff₀ hh]; linarith [hab.1]
            · rw [le_div_iff₀ hh]; linarith [hab.2])
        have e : (D - o) / h - (-D - o) / h + 1 = 2 * D / h + 1 := by
          field_simp
          ring
        linarith
      rw [Finset.card_insert_of_notMem haT] at hcard
      push_cast at hcard
      rw [← hn] at hcard
      have hDn : h * (n / 2) ≤ D := by
        have : n * h ≤ 2 * D := by
          have := (le_div_iff₀ hh).mp (by linarith : n ≤ 2 * D / h)
          linarith
        linarith
      have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDn
      have hterm : (Real.sqrt (max D s))⁻¹ ≤
          6 * (Real.sqrt h)⁻¹ * (Real.sqrt (n + 1) - Real.sqrt n) := by
        have h1 : (Real.sqrt (max D s))⁻¹ ≤ (Real.sqrt (h * (n / 2)))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (hDn.trans (le_max_left _ _)))
        have h2 : (Real.sqrt (h * (n / 2)))⁻¹ = (Real.sqrt h)⁻¹ * (Real.sqrt (n / 2))⁻¹ := by
          rw [Real.sqrt_mul hh.le, mul_inv]
        have h3 := inv_sqrt_half_le_six_mul_sqrt_succ_sub_sqrt n hn1
        calc (Real.sqrt (max D s))⁻¹ ≤ (Real.sqrt h)⁻¹ * (Real.sqrt (n / 2))⁻¹ := h2 ▸ h1
          _ ≤ (Real.sqrt h)⁻¹ * (6 * (Real.sqrt (n + 1) - Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
      calc (Real.sqrt (max D s))⁻¹ + ∑ i ∈ T, (Real.sqrt (max |o + h * (i : ℝ)| s))⁻¹
          ≤ 6 * (Real.sqrt h)⁻¹ * (Real.sqrt (n + 1) - Real.sqrt n) +
            ((Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt n) := add_le_add hterm ih
        _ = _ := by push_cast; ring

/-- Two-dimensional reciprocal-distance sum over the points at distance below `ρ`, for any
distance `d i j` dominating `|o₁ + h i|`, `|o₂ + h j|` and the separation `s`. -/
theorem sum_ite_inv_lt_le (m : ℕ) (o₁ o₂ h s ρ : ℝ) (hh : 0 < h) (hs : 0 < s) (hρ : 0 < ρ)
    (d : ℕ → ℕ → ℝ)
    (hd1 : ∀ i < m, ∀ j < m, |o₁ + h * (i : ℝ)| ≤ d i j)
    (hd2 : ∀ i < m, ∀ j < m, |o₂ + h * (j : ℝ)| ≤ d i j)
    (hds : ∀ i < m, ∀ j < m, s ≤ d i j) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if d i j < ρ then (d i j)⁻¹ else 0) ≤
      ((Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (2 * ρ / h + 1)) ^ 2 := by
  have hs0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  set P : ℕ → ℝ := fun i => (Real.sqrt (max |o₁ + h * (i : ℝ)| s))⁻¹ with hP
  set Q : ℕ → ℝ := fun j => (Real.sqrt (max |o₂ + h * (j : ℝ)| s))⁻¹ with hQ
  have hP0 : ∀ i, 0 ≤ P i := fun i => by simp only [hP]; positivity
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by simp only [hQ]; positivity
  set A : ℕ → ℝ := fun i => if |o₁ + h * (i : ℝ)| < ρ then P i else 0 with hA
  set B : ℕ → ℝ := fun j => if |o₂ + h * (j : ℝ)| < ρ then Q j else 0 with hB
  have hA0 : ∀ i, 0 ≤ A i := fun i => by simp only [hA]; split_ifs <;> [exact hP0 i; exact le_refl _]
  have hB0 : ∀ j, 0 ≤ B j := fun j => by simp only [hB]; split_ifs <;> [exact hQ0 j; exact le_refl _]
  have hpt : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
      (if d i j < ρ then (d i j)⁻¹ else 0) ≤ A i * B j := by
    intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_cases hd : d i j < ρ
    · simp only [hd, ↓reduceIte]
      have hu : |o₁ + h * (i : ℝ)| < ρ := lt_of_le_of_lt (hd1 i hi' j hj') hd
      have hv : |o₂ + h * (j : ℝ)| < ρ := lt_of_le_of_lt (hd2 i hi' j hj') hd
      simp only [hA, hB, hu, hv, ↓reduceIte, hP, hQ]
      have hmax1 : max |o₁ + h * (i : ℝ)| s ≤ d i j := max_le (hd1 i hi' j hj') (hds i hi' j hj')
      have hmax2 : max |o₂ + h * (j : ℝ)| s ≤ d i j := max_le (hd2 i hi' j hj') (hds i hi' j hj')
      have hpos1 : 0 < max |o₁ + h * (i : ℝ)| s := lt_of_lt_of_le hs (le_max_right _ _)
      have hpos2 : 0 < max |o₂ + h * (j : ℝ)| s := lt_of_lt_of_le hs (le_max_right _ _)
      have hdpos : 0 < d i j := lt_of_lt_of_le hpos1 hmax1
      rw [← mul_inv, ← Real.sqrt_mul hpos1.le]
      apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hpos1 hpos2))
      rw [Real.sqrt_le_left hdpos.le]
      nlinarith [mul_le_mul hmax1 hmax2 hpos2.le hdpos.le]
    · simp only [hd, ↓reduceIte]
      exact mul_nonneg (hA0 i) (hB0 j)
  have hsum1 : ∑ i ∈ Finset.range m, A i ≤
      (Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (2 * ρ / h + 1) := by
    set S := (Finset.range m).filter (fun i : ℕ => |o₁ + h * (i : ℝ)| < ρ) with hS
    have hAS : ∑ i ∈ Finset.range m, A i = ∑ i ∈ S, P i := by
      rw [hS, Finset.sum_filter]
    rw [hAS]
    refine (sum_inv_sqrt_max_le o₁ h s hh hs S).trans ?_
    have hcard : (S.card : ℝ) ≤ 2 * ρ / h + 1 := by
      have := uniformGrid_strip_card_le m o₁ h 0 ρ hh hρ.le
      refine le_trans ?_ this
      exact_mod_cast Finset.card_le_card (fun i hi => by
        simp only [hS, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by rw [sub_zero]; exact hi.2.le⟩)
    have : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (2 * ρ / h + 1) := Real.sqrt_le_sqrt hcard
    have h6 : 0 ≤ 6 * (Real.sqrt h)⁻¹ := by positivity
    nlinarith
  have hsum2 : ∑ j ∈ Finset.range m, B j ≤
      (Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (2 * ρ / h + 1) := by
    set S := (Finset.range m).filter (fun j : ℕ => |o₂ + h * (j : ℝ)| < ρ) with hS
    have hBS : ∑ j ∈ Finset.range m, B j = ∑ j ∈ S, Q j := by
      rw [hS, Finset.sum_filter]
    rw [hBS]
    refine (sum_inv_sqrt_max_le o₂ h s hh hs S).trans ?_
    have hcard : (S.card : ℝ) ≤ 2 * ρ / h + 1 := by
      have := uniformGrid_strip_card_le m o₂ h 0 ρ hh hρ.le
      refine le_trans ?_ this
      exact_mod_cast Finset.card_le_card (fun i hi => by
        simp only [hS, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by rw [sub_zero]; exact hi.2.le⟩)
    have : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (2 * ρ / h + 1) := Real.sqrt_le_sqrt hcard
    have h6 : 0 ≤ 6 * (Real.sqrt h)⁻¹ := by positivity
    nlinarith
  calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if d i j < ρ then (d i j)⁻¹ else 0)
      ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, A i * B j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = (∑ i ∈ Finset.range m, A i) * ∑ j ∈ Finset.range m, B j := (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ ((Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (2 * ρ / h + 1)) *
        ((Real.sqrt s)⁻¹ + 6 * (Real.sqrt h)⁻¹ * Real.sqrt (2 * ρ / h + 1)) :=
        mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun j _ => hB0 j)
          (le_trans (Finset.sum_nonneg fun i _ => hA0 i) hsum1)
    _ = _ := by ring

/-- **Sharp reciprocal-distance tail on the tagged grid.** If every point of the `m × m` tagged
grid is at distance at least `c / m` from `z`, then the normalized sum of `d⁻¹` over the grid
points at distance below `ρ` from `z` is at most `(2 / c + 12) / m + 4 ρ`. -/
theorem pressureTaggedGrid_tailSum_le (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ) (z : ℝ × ℝ) (c ρ : ℝ)
    (hc : 0 < c) (hρ : 0 < ρ)
    (hsep : ∀ i < m, ∀ j < m,
      c / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z)) :
    ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (if momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) < ρ then
          (momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z))⁻¹ else 0) ≤
      (2 / c + 12) / (m : ℝ) + 4 * ρ := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hπ0 : 0 < Real.pi := Real.pi_pos
  set h : ℝ := 2 * Real.pi / m with hh
  have hhpos : 0 < h := by positivity
  set s : ℝ := c / m with hs
  have hspos : 0 < s := by positivity
  have hcoord1 : ∀ i j : ℕ, (pressureTaggedGrid m τ₁ τ₂ i j - z).1 =
      (-Real.pi + h * τ₁ - z.1) + h * (i : ℝ) := by
    intro i j
    simp only [pressureTaggedGrid, Prod.fst_sub, hh]
    field_simp
    ring
  have hcoord2 : ∀ i j : ℕ, (pressureTaggedGrid m τ₁ τ₂ i j - z).2 =
      (-Real.pi + h * τ₂ - z.2) + h * (j : ℝ) := by
    intro i j
    simp only [pressureTaggedGrid, Prod.snd_sub, hh]
    field_simp
    ring
  have key := sum_ite_inv_lt_le m (-Real.pi + h * τ₁ - z.1) (-Real.pi + h * τ₂ - z.2) h s ρ
    hhpos hspos hρ (fun i j => momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z))
    (fun i _ j _ => by
      rw [← hcoord1 i j]
      exact (norm_fst_le _).trans (momentumProductNorm_le _))
    (fun i _ j _ => by
      rw [← hcoord2 i j]
      exact (norm_snd_le _).trans (momentumProductNorm_le _))
    hsep
  refine le_trans (mul_le_mul_of_nonneg_left key (by positivity)) ?_
  -- elementary arithmetic
  set X : ℝ := 2 * ρ / h + 1 with hX
  have hX0 : 0 ≤ X := by positivity
  set a : ℝ := (Real.sqrt s)⁻¹ with ha
  set b : ℝ := 6 * (Real.sqrt h)⁻¹ * Real.sqrt X with hb
  have ha2 : a ^ 2 = m / c := by
    rw [ha, inv_pow, Real.sq_sqrt hspos.le, hs]
    field_simp
  have hb2 : b ^ 2 = 36 * (h⁻¹ * X) := by
    rw [hb, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hhpos.le, Real.sq_sqrt hX0]
    ring
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hhX : h⁻¹ * X = (m : ℝ) ^ 2 * ρ / (2 * Real.pi ^ 2) + m / (2 * Real.pi) := by
    rw [hX, hh]
    field_simp
  have hpi1 : 36 / Real.pi ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpi2 : 36 / Real.pi ≤ 12 := by
    rw [div_le_iff₀ hπ0]
    nlinarith
  have hfin : ((m : ℝ) ^ 2)⁻¹ * (a + b) ^ 2 ≤ (2 / c + 12) / m + 4 * ρ := by
    have h1 : ((m : ℝ) ^ 2)⁻¹ * (a + b) ^ 2 ≤ ((m : ℝ) ^ 2)⁻¹ * (2 * (a ^ 2 + b ^ 2)) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have h2 : ((m : ℝ) ^ 2)⁻¹ * (2 * (a ^ 2 + b ^ 2)) =
        2 / (c * m) + (36 / Real.pi ^ 2) * ρ + 36 / Real.pi / m := by
      rw [ha2, hb2, hhX]
      field_simp
      ring
    have h3 : 2 / (c * m) + (36 / Real.pi ^ 2) * ρ + 36 / Real.pi / m ≤
        (2 / c + 12) / m + 4 * ρ := by
      have e1 : 2 / (c * m) = 2 / c / m := by rw [div_div]
      have e2 : (2 / c + 12) / (m : ℝ) = 2 / c / m + 12 / m := by ring
      rw [e1, e2]
      have : 36 / Real.pi / (m : ℝ) ≤ 12 / m := div_le_div_of_nonneg_right hpi2 hmR.le
      nlinarith
    linarith
  exact hfin

end TiltedIsing.Impl.Dimers

end
