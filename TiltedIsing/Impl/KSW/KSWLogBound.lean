-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLogFourthDeriv

/-! # KSW `|L_j|` bounds feeding the fourth derivative of the logarithm

From `a ≥ c t²`, `|a'| ≤ B t`, `|a^{(j)}| ≤ B` (`j = 2,3,4`) at a point, with `0 < t ≤ 1`, deduce
`|L_1| ≤ (B/c)/t`, `|L_j| ≤ (B/c)/t²`, and hence `|(log a)^{(4)}| ≲ t⁻⁴` (KSW (64)–(65), with
the typo `r⁻⁴ → t⁻⁴` corrected). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open scoped ContDiff

noncomputable section

/-- Pointwise bounds on `L_j = a^{(j)}/a` from a quadratic lower bound and derivative bounds. -/
theorem ksw_L_bounds {a : ℝ → ℝ} {y t c B : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hlow : c * t ^ 2 ≤ a y)
    (hd1 : |iteratedDeriv 1 a y| ≤ B * t) (hd : ∀ j, 2 ≤ j → j ≤ 4 → |iteratedDeriv j a y| ≤ B) :
    |kswL a 1 y| ≤ (B / c) / t ∧ (∀ j, 2 ≤ j → j ≤ 4 → |kswL a j y| ≤ (B / c) / t ^ 2) := by
  have hpos : 0 < a y := lt_of_lt_of_le (by positivity) hlow
  have ht2 : 0 < t ^ 2 := by positivity
  have hdiv : ∀ (j : ℕ) (m : ℝ), |iteratedDeriv j a y| ≤ m → |kswL a j y| ≤ m / (c * t ^ 2) := by
    intro j m hm
    unfold kswL
    rw [abs_div, abs_of_pos hpos]
    calc |iteratedDeriv j a y| / a y ≤ |iteratedDeriv j a y| / (c * t ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hlow
      _ ≤ m / (c * t ^ 2) := div_le_div_of_nonneg_right hm (by positivity)
  refine ⟨?_, fun j h2 h4 => ?_⟩
  · have := hdiv 1 (B * t) hd1
    refine this.trans (le_of_eq ?_)
    field_simp
  · have := hdiv j B (hd j h2 h4)
    refine this.trans (le_of_eq ?_)
    field_simp

/-- `|(log a)^{(4)}| ≲ t⁻⁴` from a quadratic lower bound and derivative bounds (KSW (64)–(65)). -/
theorem ksw_log_fourth_deriv_quadratic {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {U : Set ℝ}
    (hU : IsOpen U) (hpos : ∀ y ∈ U, 0 < a y) {y t c B : ℝ} (hy : y ∈ U) (hc : 0 < c)
    (hB : 0 ≤ B) (ht : 0 < t) (ht1 : t ≤ 1) (hlow : c * t ^ 2 ≤ a y)
    (hd1 : |iteratedDeriv 1 a y| ≤ B * t)
    (hd : ∀ j, 2 ≤ j → j ≤ 4 → |iteratedDeriv j a y| ≤ B) :
    |iteratedDeriv 4 (fun x => Real.log (a x)) y| ≤
      (6 * (B / c) ^ 4 + 12 * (B / c) ^ 3 + 7 * (B / c) ^ 2 + (B / c)) / t ^ 4 := by
  obtain ⟨h1, hj⟩ := ksw_L_bounds hc ht hlow hd1 hd
  exact ksw_log_fourth_deriv_bound ha hU hpos hy ht ht1 (by positivity) h1
    (hj 2 le_rfl (by norm_num)) (hj 3 (by norm_num) (by norm_num)) (hj 4 (by norm_num) le_rfl)

end

end TiltedIsing.KSWDraft

