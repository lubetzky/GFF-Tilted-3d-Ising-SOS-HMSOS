-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthFamily
import TiltedIsing.Impl.RG.ReferencePlanarGaussianNormalization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Gaussian bounds at a fixed width

The unit-cutoff frame uses width equal to the fixed initial scale.
These facts concern the full Gaussian potential, independently of the endpoint.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The width Gaussian is real and nonnegative. -/
theorem referencePlanar_widthPotential_nonneg (w : ℝ) (x : ℝ × ℝ) :
    0 ≤ (referencePlanar_widthPotential w x).re := by
  rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
  simp only [Complex.ofReal_re]
  positivity

/-- The width Gaussian is integrable for every nonzero width. -/
theorem referencePlanar_widthPotential_integrable (w : ℝ) (hw : w ≠ 0) :
    Integrable (referencePlanar_widthPotential w) := by
  have hb : 0 < (w ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hw)
  have h : Integrable (fun x : ℝ => Real.exp (-((w ^ 2)⁻¹) * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hp : Integrable (fun y : ℝ × ℝ =>
      Real.exp (-((w ^ 2)⁻¹) * y.1 ^ 2) *
        Real.exp (-((w ^ 2)⁻¹) * y.2 ^ 2)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact h.mul_prod h
  have heq : referencePlanar_widthPotential w = fun y =>
      ((((w ^ 2)⁻¹ * Real.pi⁻¹) *
        (Real.exp (-((w ^ 2)⁻¹) * y.1 ^ 2) *
          Real.exp (-((w ^ 2)⁻¹) * y.2 ^ 2)) : ℝ) : ℂ) := by
    funext y
    rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
    congr 1
    rw [← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv]
    ring
  rw [heq]
  exact (hp.const_mul _).ofReal

/-- The width Gaussian has total mass one for every nonzero width. -/
theorem referencePlanar_widthPotential_integral (w : ℝ) (hw : w ≠ 0) :
    ∫ y : ℝ × ℝ, referencePlanar_widthPotential w y = 1 := by
  have hb : 0 < (w ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hw)
  have h1 : (∫ x : ℝ, Real.exp (-((w ^ 2)⁻¹) * x ^ 2)) =
      Real.sqrt (Real.pi / (w ^ 2)⁻¹) := integral_gaussian _
  have h2 : (∫ y : ℝ × ℝ,
      Real.exp (-((w ^ 2)⁻¹) * y.1 ^ 2) *
        Real.exp (-((w ^ 2)⁻¹) * y.2 ^ 2)) = Real.pi / (w ^ 2)⁻¹ := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    calc
      _ = (∫ x : ℝ, Real.exp (-((w ^ 2)⁻¹) * x ^ 2)) *
          (∫ x : ℝ, Real.exp (-((w ^ 2)⁻¹) * x ^ 2)) :=
        integral_prod_mul _ _
      _ = _ := by rw [h1, ← pow_two, Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)]
  rw [show referencePlanar_widthPotential w = fun y =>
      ((((w ^ 2)⁻¹ * Real.pi⁻¹) *
        (Real.exp (-((w ^ 2)⁻¹) * y.1 ^ 2) *
          Real.exp (-((w ^ 2)⁻¹) * y.2 ^ 2)) : ℝ) : ℂ) by
    funext y
    rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
    congr 1
    rw [← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv]
    ring]
  rw [integral_complex_ofReal, integral_const_mul, h2]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero _ hw
  field_simp
  norm_num

/-- The full Gaussian has a width-dependent uniform bound. -/
theorem referencePlanar_widthPotential_norm_le (w : ℝ) (x : ℝ × ℝ) :
    ‖referencePlanar_widthPotential w x‖ ≤ (w ^ 2)⁻¹ * Real.pi⁻¹ := by
  rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he : Real.exp (-((x.1 ^ 2 + x.2 ^ 2) / w ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (x.1 ^ 2 + x.2 ^ 2) / w ^ 2 := by positivity
    linarith
  nlinarith [show 0 ≤ (w ^ 2)⁻¹ * Real.pi⁻¹ by positivity]

/-- The width Gaussian is even, as required by the reference interaction. -/
theorem referencePlanar_widthPotential_neg (w : ℝ) (x : ℝ × ℝ) :
    referencePlanar_widthPotential w (-x) = referencePlanar_widthPotential w x := by
  simp [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]

end TiltedIsing.Impl.RG
