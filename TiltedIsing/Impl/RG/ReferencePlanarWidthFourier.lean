-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthPeriodization
public import TiltedIsing.Impl.RG.ReferencePlanarGaussianFourierReadout
import Mathlib.Tactic

/-! # Fourier integral of the scaled Gaussian periodization -/

public section
open MeasureTheory
open scoped Real
namespace TiltedIsing.Impl.RG

/-- The Fourier integral of one scaled theta factor. -/
theorem referencePlanar_widthTheta_fourier (w L : ℝ) (hw : 0 < w) (hL : 0 < L)
    (b : ℤ) :
    (∫ t in (0 : ℝ)..L, (periodizedGaussianOne (L / w) (t / w) : ℂ) *
      circleCharacter L (-b) t) =
      (w : ℂ) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi / (L / w) * b : ℝ) : ℂ) ^ 2 / 4)) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hchar : ∀ t : ℝ, circleCharacter L (-b) t = circleCharacter (L / w) (-b) (t / w) := by
    intro t
    unfold circleCharacter
    congr 2
    field_simp
  simp_rw [hchar]
  let f : ℝ → ℂ := fun t => (periodizedGaussianOne (L / w) t : ℂ) * circleCharacter (L / w) (-b) t
  change (∫ t in (0 : ℝ)..L, f (t / w)) = _
  rw [intervalIntegral.integral_comp_div f hw0]
  simp only [zero_div, Complex.real_smul]
  rw [intervalIntegral_periodizedGaussianOne_mul (div_pos hL hw)]

/-- The Fourier coefficient of the actual scaled periodization on the square
cell. Its exponent uses the transported width through the scaled side `L / w`. -/
theorem referencePlanar_widthPeriodicLift_fourier (w L : ℝ) (hw : 0 < w) (hL : 0 < L)
    (p : ℤ × ℤ) :
    (∫ x in Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L,
      referencePlanar_widthPeriodicLift w L x *
        (circleCharacter L (-p.1) x.1 * circleCharacter L (-p.2) x.2)) =
      Complex.exp (-((2 * Real.pi / (L / w) * p.1 : ℝ) : ℂ) ^ 2 / 4) *
      Complex.exp (-((2 * Real.pi / (L / w) * p.2 : ℝ) : ℂ) ^ 2 / 4) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
  have hs : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hp]
    norm_num
  have heq : ∀ x : ℝ × ℝ,
      referencePlanar_widthPeriodicLift w L x *
        (circleCharacter L (-p.1) x.1 * circleCharacter L (-p.2) x.2) =
      (((w : ℂ)^2)⁻¹ * (Real.pi : ℂ)⁻¹) *
        (((periodizedGaussianOne (L / w) (x.1 / w) : ℂ) * circleCharacter L (-p.1) x.1) *
         ((periodizedGaussianOne (L / w) (x.2 / w) : ℂ) * circleCharacter L (-p.2) x.2)) := by
    intro x
    simp only [referencePlanar_widthPeriodicLift, referenceUV_gaussianTorusPotential_toSquareTorus,
      referenceUV_theta_eq_periodizedGaussianOne, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      div_eq_mul_inv]
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_const_mul,
    TiltedIsing.Impl.Reference.GMT20Parameters.setIntegral_box_mul hL.le
      (fun t => (periodizedGaussianOne (L / w) (t / w) : ℂ) * circleCharacter L (-p.1) t)
      (fun t => (periodizedGaussianOne (L / w) (t / w) : ℂ) * circleCharacter L (-p.2) t),
    referencePlanar_widthTheta_fourier w L hw hL, referencePlanar_widthTheta_fourier w L hw hL]
  calc
    _ = (((w : ℂ)^2)⁻¹ * (w : ℂ)^2) * ((Real.pi : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
        (Complex.exp (-((2 * Real.pi / (L / w) * p.1 : ℝ) : ℂ) ^ 2 / 4) *
         Complex.exp (-((2 * Real.pi / (L / w) * p.2 : ℝ) : ℂ) ^ 2 / 4)) := by ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hp, inv_mul_cancel₀ (pow_ne_zero 2 hwc)]; ring

/-- Specialization of the actual periodized Gaussian Fourier coefficient. -/
theorem referencePlanar_p115PeriodicLift_fourier (s Δ L : ℝ)
    (hs : 0 < s) (hΔ : 0 < Δ) (hL : 0 < L) (p : ℤ × ℤ) :
    (∫ x in Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L,
      referencePlanar_widthPeriodicLift (s / Real.sqrt Δ) L x *
        (circleCharacter L (-p.1) x.1 * circleCharacter L (-p.2) x.2)) =
      Complex.exp (-((2 * Real.pi / (L / (s / Real.sqrt Δ)) * p.1 : ℝ) : ℂ) ^ 2 / 4) *
      Complex.exp (-((2 * Real.pi / (L / (s / Real.sqrt Δ)) * p.2 : ℝ) : ℂ) ^ 2 / 4) :=
  referencePlanar_widthPeriodicLift_fourier _ L (div_pos hs (Real.sqrt_pos.2 hΔ)) hL p

end TiltedIsing.Impl.RG
