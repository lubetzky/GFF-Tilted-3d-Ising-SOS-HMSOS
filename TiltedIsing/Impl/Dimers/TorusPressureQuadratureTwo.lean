-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureLogRegularity
import Mathlib.Tactic

/-! # Two-dimensional tagged quadrature for the pressure symbol

Quantitative tensor-product quadrature, uniform in the seam offsets. This
supplies the continuous truncated-log step of the pressure Riemann sums.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Dimers

/-- Uniform tagged quadrature on the unit square, with an explicit error
bound in terms of the product-norm Lipschitz constant. -/
theorem uniformSquareQuadrature_lipschitz_error (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hlip : ∀ x y, |f x - f y| ≤ C * ‖x - y‖)
    (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m,
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          f ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) -
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y)| ≤ 2 * C / m := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, f (x, y)
  have hslice (x : ℝ) : Continuous (fun y => f (x, y)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hglip (x x' : ℝ) : |g x - g x'| ≤ C * |x - x'| := by
    change |(∫ y in (0 : ℝ)..1, f (x, y)) - ∫ y in (0 : ℝ)..1, f (x', y)| ≤ _
    rw [← intervalIntegral.integral_sub ((hslice x).intervalIntegrable _ _)
      ((hslice x').intervalIntegrable _ _), ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun y => f (x, y) - f (x', y))
      (C := C * |x - x'|) (fun y _ => by
        simpa [Prod.norm_def] using hlip (x, y) (x', y))
    simpa using hb
  have hg : Continuous g := by
    have hL : LipschitzWith ⟨C, hC⟩ g := LipschitzWith.of_dist_le_mul
      (fun x y => by
        change |g x - g y| ≤ C * |x - y|
        exact hglip x y)
    exact hL.continuous
  have houter := uniformQuadrature_lipschitz_error g hg C hC hglip m hm τ₁ hτ₁
  have hinner (i : ℕ) :
      |(m : ℝ)⁻¹ * (∑ j ∈ Finset.range m,
        f ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) -
          g (((i : ℝ) + τ₁) / m)| ≤ C / m := by
    apply uniformQuadrature_lipschitz_error _ (hslice _) C hC _ m hm τ₂ hτ₂
    intro y y'
    simpa [Prod.norm_def] using
      hlip ((((i : ℝ) + τ₁) / m), y) ((((i : ℝ) + τ₁) / m), y')
  have herr :
      |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m,
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          f ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) -
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g (((i : ℝ) + τ₁) / m)| ≤ C / m := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hmR)]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hmR.le)).trans
    have hsum := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hinner i)
    have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmR.le)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hmR), one_mul] using hscaled
  calc
    _ ≤ |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m,
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          f ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) -
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g (((i : ℝ) + τ₁) / m)| +
      |(m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, g (((i : ℝ) + τ₁) / m)) -
        ∫ x in (0 : ℝ)..1, g x| := abs_sub_le _ _ _
    _ ≤ C / m + C / m := add_le_add herr houter
    _ = 2 * C / m := by ring

end TiltedIsing.Impl.Dimers
