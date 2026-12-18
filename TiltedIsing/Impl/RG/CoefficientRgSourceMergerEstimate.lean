-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums
import Mathlib.Tactic

/-! # Two-source merger and ultraviolet bounds in the shell convention -/

public section

namespace TiltedIsing.Impl.RG

/-- The resolved two-source merger bound implies the sharper shell clause
at all scales. A stretched exponential bound for the initial two-source
kernel gives its sharper clause with the same constants, by the zero-scale
instance of the same inequality (Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgTwoSourceShellBounds_of_mergerEstimate
    (D : InfraredShellData)
    (W : ℕ → (Fin 2 → CoefficientRgEdge) → ℂ)
    (Wuv : (Fin 2 → CoefficientRgEdge) → ℂ)
    {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hW : ∀ j e, ‖W j e‖ ≤ B *
      ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
        ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
        Real.exp (-c * Real.sqrt (infraredScale D k * coefficientRgEdgeTupleDiameter e)))
    (hUv : ∀ e, ‖Wuv e‖ ≤ B *
      Real.exp (-c * Real.sqrt (infraredScale D 0 * coefficientRgEdgeTupleDiameter e))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j e, ‖W j e‖ ≤ C * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        (1 + infraredScale D 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-(c / 2) * Real.sqrt (infraredScale D j * coefficientRgEdgeTupleDiameter e))) ∧
      (∀ e, ‖Wuv e‖ ≤ C *
        (1 + infraredScale D 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-(c / 2) * Real.sqrt (infraredScale D 0 * coefficientRgEdgeTupleDiameter e))) := by
  obtain ⟨C, hC, hsum⟩ := twoSourceScaleSum_le (θ := 3 / 4) (by norm_num) (by norm_num) hc
  refine ⟨B * C, mul_pos hB hC, ?_, ?_⟩
  · intro j e
    let R := infraredScale D 0 * coefficientRgEdgeTupleDiameter e
    have hR : 0 ≤ R := mul_nonneg (by simpa [infraredScale] using D.dStar.property.le)
      (coefficientRgEdgeTupleDiameter_nonneg e)
    have he (k : ℕ) : infraredScale D k * coefficientRgEdgeTupleDiameter e =
        R / 2 ^ k := infraredScale_mul_eq_div _ _ _
    have hsumEq :
        (∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
          Real.exp (-c * Real.sqrt (infraredScale D k * coefficientRgEdgeTupleDiameter e))) =
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) * Real.exp (-c * Real.sqrt (R / 2 ^ k)) :=
      Finset.sum_congr rfl fun k _ => by rw [he k]
    have hb := hW j e
    rw [hsumEq] at hb
    rw [two_rpow_neg_three_mul_div_four_eq, he j]
    simpa only [mul_assoc, R] using
      hb.trans (mul_le_mul_of_nonneg_left (hsum R hR j) hB.le)
  · intro e
    let R := infraredScale D 0 * coefficientRgEdgeTupleDiameter e
    have hR : 0 ≤ R := mul_nonneg (by simpa [infraredScale] using D.dStar.property.le)
      (coefficientRgEdgeTupleDiameter_nonneg e)
    have h := hsum R hR 0
    norm_num at h
    have hb := mul_le_mul_of_nonneg_left h hB.le
    simpa only [R, mul_assoc, neg_mul] using
      (hUv e).trans (by simpa only [R, mul_assoc, neg_mul] using hb)

/-! ## Statement

The input is the scale-resolved bound for the kernel with the unique
two-source merger, retaining its stretched exponential at merger scale.
The ultraviolet kernel has a zero-scale stretched exponential.
The output matches the two sharper clauses of the shell statement with
one constant and exponential coefficient c/2. The remaining physical
input is the merger bound for the actual source-only coefficients.
-/

end TiltedIsing.Impl.RG
