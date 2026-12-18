-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureNormalization
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Stable full/reference denominators

The actual reciprocal subtraction in the proof of Lemma 5.20 [`lem:running-curvature`]. These estimates
also cover the convex interpolations used in the final sentence of the
proof of `lem:running-curvature`.
-/

public section
namespace TiltedIsing.Impl.RG

/-- A perturbation smaller than half the reference denominator cannot
create a zero, uniformly over convex interpolation parameters. -/
theorem runningCurvature_denominator_lower {A E : ℂ} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hE : ‖E‖ ≤ ‖A‖ / 2) :
    ‖A‖ / 2 ≤ ‖A + (t : ℂ) * E‖ := by
  have ht : ‖(t : ℂ) * E‖ ≤ ‖E‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  have htri := norm_add_le (A + (t : ℂ) * E) (-((t : ℂ) * E))
  simp only [add_neg_cancel_right, norm_neg] at htri
  linarith

/-- Subtraction of the source full and reference propagators is exactly
the quadratic Taylor remainder divided by their two denominators. -/
theorem runningCurvature_reciprocal_sub {A E f : ℂ}
    (hA : A ≠ 0) (hAE : A + E ≠ 0) :
    f / (A + E) - f / A = -(f * E) / (A * (A + E)) := by
  field_simp
  ring

/-- The reciprocal difference gains the relative curvature. -/
theorem runningCurvature_reciprocal_sub_norm {A E f : ℂ}
    (hA : A ≠ 0) (hE : ‖E‖ ≤ ‖A‖ / 2) :
    ‖f / (A + E) - f / A‖ ≤ 2 * ‖f‖ * ‖E‖ / ‖A‖ ^ 2 := by
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hlo : ‖A‖ / 2 ≤ ‖A + E‖ := by
    simpa using runningCurvature_denominator_lower (A := A) (E := E)
      (t := 1) (by norm_num) (by norm_num) hE
  have hAE : A + E ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖A‖ / 2).trans_le hlo)
  rw [runningCurvature_reciprocal_sub hA hAE, norm_div, norm_neg, norm_mul, norm_mul]
  calc
    _ ≤ (‖f‖ * ‖E‖) / (‖A‖ * (‖A‖ / 2)) := by gcongr
    _ = _ := by ring

/-- Quantitative denominator control on every running shell, uniform in
the history. `A` is the common multiplier times the linear dispersion;
`E` is the unnormalized quadratic remainder. -/
theorem runningCurvature_shell_denominators_of_bounds
    {ε s₀ c B : ℝ} (hε : ε ≤ 1 / 2) (hs₀ : 0 < s₀)
    (_hc : 0 < c) (hB : 0 ≤ B) (hsmall : B * s₀ ≤ c / 2)
    {Z : ℕ → ℝ} (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε)
    (k : ℕ) (A E : ℂ)
    (hA : c * (s₀ / (2 : ℝ) ^ k) ≤ ‖A‖)
    (hE : ‖E‖ ≤ B * (s₀ / (2 : ℝ) ^ k) ^ 2) :
    ‖E / (Z k : ℂ)‖ ≤ ‖A‖ / 2 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      c * (s₀ / (2 : ℝ) ^ k) / 2 ≤ ‖A + (t : ℂ) * (E / (Z k : ℂ))‖ := by
  let s := s₀ / (2 : ℝ) ^ k
  have hs : 0 < s := by dsimp [s]; positivity
  have hε' : ε < 1 := by linarith
  have hZp := (runningNormalization_lower_bound hε' hZ₀ hZ k).1
  have hr : s / Z k ≤ s₀ :=
    (runningCurvatureRatio_bound hε' hs₀.le hZ₀ hZ k).trans
      (runningCurvatureRatio_le_initial hε hs₀.le k)
  have he : ‖E / (Z k : ℂ)‖ ≤ ‖A‖ / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZp]
    calc
      ‖E‖ / Z k ≤ (B * s ^ 2) / Z k := by gcongr
      _ = B * (s / Z k) * s := by ring
      _ ≤ B * s₀ * s := by gcongr
      _ ≤ (c / 2) * s := by gcongr
      _ ≤ ‖A‖ / 2 := by nlinarith
  exact ⟨he, fun t ht₀ ht₁ => (by gcongr : c * s / 2 ≤ ‖A‖ / 2).trans
    (runningCurvature_denominator_lower ht₀ ht₁ he)⟩

/-- The source multiplier difference has the precise geometric gain
`s₀ 2^{-(1-η)k}` compared with an ordinary size-`1/s_k` symbol.
All constants precede the history and the momentum-dependent values. -/
theorem runningCurvature_shell_difference_of_bounds
    {ε s₀ c B : ℝ} (hε : ε ≤ 1 / 2) (hs₀ : 0 < s₀)
    (hc : 0 < c) (hB : 0 ≤ B) (hsmall : B * s₀ ≤ c / 2)
    {Z : ℕ → ℝ} (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε)
    (k : ℕ) (A E f : ℂ)
    (hA : c * (s₀ / (2 : ℝ) ^ k) ≤ ‖A‖)
    (hE : ‖E‖ ≤ B * (s₀ / (2 : ℝ) ^ k) ^ 2) :
    ‖f / (A + E / (Z k : ℂ)) - f / A‖ ≤
      (2 * B / c ^ 2) * ‖f‖ *
        (s₀ * (2 : ℝ) ^ (-((1 - runningCurvatureEta ε) * (k : ℝ)))) /
          (s₀ / (2 : ℝ) ^ k) := by
  let s := s₀ / (2 : ℝ) ^ k
  have hs : 0 < s := by dsimp [s]; positivity
  have hZp := (runningNormalization_lower_bound (by linarith : ε < 1) hZ₀ hZ k).1
  have hAp : 0 < ‖A‖ := (mul_pos hc hs).trans_le hA
  have he := (runningCurvature_shell_denominators_of_bounds hε hs₀ hc hB hsmall
    hZ₀ hZ k A E hA hE).1
  have hb := runningCurvature_reciprocal_sub_norm (norm_pos_iff.mp hAp) he (f := f)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZp] at hb
  calc
    _ ≤ 2 * ‖f‖ * (‖E‖ / Z k) / ‖A‖ ^ 2 := hb
    _ ≤ 2 * ‖f‖ * ((B * s ^ 2) / Z k) / (c * s) ^ 2 := by gcongr
    _ = (2 * B / c ^ 2) * ‖f‖ * (s / Z k) / s := by field_simp
    _ ≤ (2 * B / c ^ 2) * ‖f‖ * runningCurvatureRatio s₀ ε k / s := by
      gcongr
      exact runningCurvatureRatio_bound (by linarith) hs₀.le hZ₀ hZ k
    _ = _ := by rw [runningCurvatureRatio_eq_rpow (by linarith)]

end TiltedIsing.Impl.RG
