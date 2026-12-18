-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # KSW fourth derivative of a logarithm

For `a` smooth and positive on an open set `U`, with `L_j = a^{(j)} / a`:
`(log a)^{(4)} = -6 L₁⁴ + 12 L₁² L₂ - 3 L₂² - 4 L₁ L₃ + L₄` on `U` (KSW Eq. (64)), and the
resulting bound `|(log a)^{(4)}| ≲ t^{-4}` when `|L_j| ≲ t^{-j}` (j ≤ 2), `t^{-2}` (j = 3, 4). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter
open scoped ContDiff Topology

noncomputable section

/-- The normalized derivatives `L_j = a^{(j)} / a`. -/
def kswL (a : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv j a x / a x

theorem ksw_hasDerivAt_iter {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (i : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv i a) (iteratedDeriv (i + 1) a y) y := by
  have hd : Differentiable ℝ (iteratedDeriv i a) :=
    ha.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _)
  have := (hd y).hasDerivAt
  rwa [iteratedDeriv_succ] at ⊢

theorem ksw_hasDerivAt_L {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (j : ℕ) {y : ℝ} (hy : a y ≠ 0) :
    HasDerivAt (kswL a j) (kswL a (j + 1) y - kswL a 1 y * kswL a j y) y := by
  have h0 : HasDerivAt a (iteratedDeriv 1 a y) y := by
    simpa using ksw_hasDerivAt_iter ha 0 y
  have := (ksw_hasDerivAt_iter ha j y).div h0 hy
  unfold kswL
  convert this using 1
  field_simp

theorem ksw_iteratedDeriv_succ_of_eq {g E E' : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {j : ℕ}
    (hE : ∀ y ∈ U, iteratedDeriv j g y = E y) (hd : ∀ y ∈ U, HasDerivAt E (E' y) y) :
    ∀ y ∈ U, iteratedDeriv (j + 1) g y = E' y := by
  intro y hy
  have hev : iteratedDeriv j g =ᶠ[𝓝 y] E :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hE z hz
  rw [iteratedDeriv_succ, hev.deriv_eq]
  exact (hd y hy).deriv

/-- KSW Eq. (64): the fourth derivative of `log a` in terms of `L_j = a^{(j)} / a`. -/
theorem ksw_log_fourth_deriv {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {U : Set ℝ} (hU : IsOpen U)
    (hpos : ∀ y ∈ U, 0 < a y) :
    ∀ y ∈ U, iteratedDeriv 4 (fun x => Real.log (a x)) y =
      -6 * kswL a 1 y ^ 4 + 12 * kswL a 1 y ^ 2 * kswL a 2 y - 3 * kswL a 2 y ^ 2
        - 4 * kswL a 1 y * kswL a 3 y + kswL a 4 y := by
  have hL : ∀ j y, y ∈ U → HasDerivAt (kswL a j)
      (kswL a (j + 1) y - kswL a 1 y * kswL a j y) y :=
    fun j y hy => ksw_hasDerivAt_L ha j (hpos y hy).ne'
  have T1 : ∀ y ∈ U, iteratedDeriv 1 (fun x => Real.log (a x)) y = kswL a 1 y := by
    intro y hy
    have h0 : HasDerivAt a (iteratedDeriv 1 a y) y := by
      simpa using ksw_hasDerivAt_iter ha 0 y
    rw [iteratedDeriv_one]
    exact (h0.log (hpos y hy).ne').deriv
  have T2 := ksw_iteratedDeriv_succ_of_eq (E := kswL a 1)
    (E' := fun y => kswL a 2 y - kswL a 1 y * kswL a 1 y) hU T1 (fun y hy => hL 1 y hy)
  have T3 := ksw_iteratedDeriv_succ_of_eq
    (E := fun y => kswL a 2 y - kswL a 1 y * kswL a 1 y)
    (E' := fun y => kswL a 3 y - 3 * kswL a 1 y * kswL a 2 y + 2 * kswL a 1 y ^ 3) hU T2
    (fun y hy => by
      have := (hL 2 y hy).sub ((hL 1 y hy).mul (hL 1 y hy))
      convert this using 1
      ring)
  have T4 := ksw_iteratedDeriv_succ_of_eq
    (E := fun y => kswL a 3 y - 3 * kswL a 1 y * kswL a 2 y + 2 * kswL a 1 y ^ 3)
    (E' := fun y => -6 * kswL a 1 y ^ 4 + 12 * kswL a 1 y ^ 2 * kswL a 2 y
      - 3 * kswL a 2 y ^ 2 - 4 * kswL a 1 y * kswL a 3 y + kswL a 4 y) hU T3
    (fun y hy => by
      have := ((hL 3 y hy).sub ((((hL 1 y hy).const_mul 3).mul (hL 2 y hy)))).add
        (((hL 1 y hy).pow 3).const_mul 2)
      convert this using 1
      simp
      ring)
  exact T4

/-- The resulting bound: if `|L_1| ≤ K/t`, `|L_2| ≤ K/t²`, `|L_3|, |L_4| ≤ K/t²` at a point
with `0 < t ≤ 1`, then `|(log a)^{(4)}| ≤ (6K⁴+12K³+7K²+K)/t⁴`. -/
theorem ksw_log_fourth_deriv_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {U : Set ℝ} (hU : IsOpen U)
    (hpos : ∀ y ∈ U, 0 < a y) {y t K : ℝ} (hy : y ∈ U) (ht : 0 < t) (ht1 : t ≤ 1) (hK : 0 ≤ K)
    (h1 : |kswL a 1 y| ≤ K / t) (h2 : |kswL a 2 y| ≤ K / t ^ 2)
    (h3 : |kswL a 3 y| ≤ K / t ^ 2) (h4 : |kswL a 4 y| ≤ K / t ^ 2) :
    |iteratedDeriv 4 (fun x => Real.log (a x)) y| ≤
      (6 * K ^ 4 + 12 * K ^ 3 + 7 * K ^ 2 + K) / t ^ 4 := by
  rw [ksw_log_fourth_deriv ha hU hpos y hy]
  set l1 := kswL a 1 y
  set l2 := kswL a 2 y
  set l3 := kswL a 3 y
  set l4 := kswL a 4 y
  have ht2 : 0 < t ^ 2 := by positivity
  have ht4 : 0 < t ^ 4 := by positivity
  have hp : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  -- all five terms, bounded by multiples of 1/t⁴
  have e1 : |-6 * l1 ^ 4| ≤ 6 * K ^ 4 / t ^ 4 := by
    rw [abs_mul, abs_pow]
    have : |l1| ^ 4 ≤ (K / t) ^ 4 := by gcongr
    calc |(-6 : ℝ)| * |l1| ^ 4 ≤ 6 * (K / t) ^ 4 := by
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          exact mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by rw [div_pow]; ring
  have e2 : |12 * l1 ^ 2 * l2| ≤ 12 * K ^ 3 / t ^ 4 := by
    rw [abs_mul, abs_mul, abs_pow]
    have a1 : |l1| ^ 2 ≤ (K / t) ^ 2 := by gcongr
    calc |(12 : ℝ)| * |l1| ^ 2 * |l2| ≤ 12 * (K / t) ^ 2 * (K / t ^ 2) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) h2 (abs_nonneg _)
            (by positivity)
      _ = _ := by field_simp
  have e3 : |3 * l2 ^ 2| ≤ 3 * K ^ 2 / t ^ 4 := by
    rw [abs_mul, abs_pow]
    have : |l2| ^ 2 ≤ (K / t ^ 2) ^ 2 := by gcongr
    calc |(3 : ℝ)| * |l2| ^ 2 ≤ 3 * (K / t ^ 2) ^ 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by field_simp
  have e4 : |4 * l1 * l3| ≤ 4 * K ^ 2 / t ^ 4 := by
    rw [abs_mul, abs_mul]
    have : |l1| * |l3| ≤ K / t * (K / t ^ 2) := by gcongr
    have h5 : K / t * (K / t ^ 2) = K ^ 2 / t ^ 3 := by field_simp
    have h6 : K ^ 2 / t ^ 3 ≤ K ^ 2 / t ^ 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [pow_pos ht 3]
    calc |(4 : ℝ)| * |l1| * |l3| = 4 * (|l1| * |l3|) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
      _ ≤ 4 * (K ^ 2 / t ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith
      _ = _ := by ring
  have e5 : |l4| ≤ K / t ^ 4 := by
    refine h4.trans ?_
    apply div_le_div_of_nonneg_left hK (by positivity)
    nlinarith
  have hsum : |-6 * l1 ^ 4 + 12 * l1 ^ 2 * l2 - 3 * l2 ^ 2 - 4 * l1 * l3 + l4| ≤
      |-6 * l1 ^ 4| + |12 * l1 ^ 2 * l2| + |3 * l2 ^ 2| + |4 * l1 * l3| + |l4| := by
    have := abs_add_le (-6 * l1 ^ 4 + 12 * l1 ^ 2 * l2 - 3 * l2 ^ 2 - 4 * l1 * l3) l4
    have := abs_sub (-6 * l1 ^ 4 + 12 * l1 ^ 2 * l2 - 3 * l2 ^ 2) (4 * l1 * l3)
    have := abs_sub (-6 * l1 ^ 4 + 12 * l1 ^ 2 * l2) (3 * l2 ^ 2)
    have := abs_add_le (-6 * l1 ^ 4) (12 * l1 ^ 2 * l2)
    linarith
  calc _ ≤ _ := hsum
    _ ≤ 6 * K ^ 4 / t ^ 4 + 12 * K ^ 3 / t ^ 4 + 3 * K ^ 2 / t ^ 4 + 4 * K ^ 2 / t ^ 4
        + K / t ^ 4 := by gcongr
    _ = _ := by ring

end

end TiltedIsing.KSWDraft
