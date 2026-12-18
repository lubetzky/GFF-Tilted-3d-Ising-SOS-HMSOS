-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthFourier
public import TiltedIsing.Impl.RG.ReferencePlanarWidthPotentialBounds
import Mathlib.Tactic

/-! # Fourier coefficients of the width-scaled quotient potential -/

public section
open MeasureTheory
open scoped Real
namespace TiltedIsing.Impl.RG
open Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters

/-- Fourier coefficients of the actual width-scaled quotient potential, in
unnormalized Haar convention. -/
theorem referencePlanar_widthTorusPotential_fourier (T w : ℝ)
    (hT : 0 < T) (hw : 0 < w) [Fact (0 < w * T)] (p : ℤ × ℤ) :
    referenceUV_potentialFourier (w * T) (referencePlanar_widthTorusPotential T w hT hw) p =
      gaussianWeight T p := by
  have h1 (b : ℤ) :
      (∫ z : AddCircle (w * T),
        (referenceUV_thetaCircle T (AddCircle.equivAddCircle (w*T) T
          (mul_pos hw hT).ne' hT.ne' z) : ℂ) * fourier (-b) z) =
      (w : ℂ) * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi / T * b : ℝ) : ℂ) ^ 2 / 4)) := by
    rw [← AddCircle.intervalIntegral_preimage (w*T) 0]
    simp only [zero_add, AddCircle.equivAddCircle_apply_mk, referenceUV_thetaCircle_coe,
      referenceUV_theta_eq_periodizedGaussianOne]
    have hc : ∀ t : ℝ, fourier (-b) (t : AddCircle (w*T)) = circleCharacter (w*T) (-b) t := by
      intro t
      rw [fourier_coe_apply]
      unfold circleCharacter
      congr 1
      push_cast
      ring
    simp_rw [hc]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hT.ne', hw.ne'] using
      (referencePlanar_widthTheta_fourier w (w*T) hw (mul_pos hw hT) b)
  unfold referenceUV_potentialFourier referencePlanar_widthTorusPotential
    referencePlanar_widthTorusBack referenceUV_gaussianTorusPotential referenceUV_densityPhase
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hs : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hp]
    norm_num
  have heq : ∀ z : ReferenceUVSquareTorus (w*T),
      ((w ^ 2)⁻¹ : ℂ) *
          ((Real.pi⁻¹ * referenceUV_thetaCircle T (AddCircle.equivAddCircle (w*T) T
            (mul_pos hw hT).ne' hT.ne' z.1) * referenceUV_thetaCircle T
              (AddCircle.equivAddCircle (w*T) T (mul_pos hw hT).ne' hT.ne' z.2) : ℝ) : ℂ) *
          (fourier (-p.1) z.1 * fourier (-p.2) z.2) =
      ((w : ℂ)^2)⁻¹ * (Real.pi : ℂ)⁻¹ *
        (((referenceUV_thetaCircle T (AddCircle.equivAddCircle (w*T) T
          (mul_pos hw hT).ne' hT.ne' z.1) : ℂ) * fourier (-p.1) z.1) *
         ((referenceUV_thetaCircle T (AddCircle.equivAddCircle (w*T) T
          (mul_pos hw hT).ne' hT.ne' z.2) : ℂ) * fourier (-p.2) z.2)) := by
    intro z
    push_cast
    ring
  change (∫ z : ReferenceUVSquareTorus (w*T), ((w ^ 2)⁻¹ : ℂ) *
    ((Real.pi⁻¹ * referenceUV_thetaCircle T (AddCircle.equivAddCircle (w*T) T
      (mul_pos hw hT).ne' hT.ne' z.1) * referenceUV_thetaCircle T
      (AddCircle.equivAddCircle (w*T) T (mul_pos hw hT).ne' hT.ne' z.2) : ℝ) : ℂ) *
    (fourier (-p.1) z.1 * fourier (-p.2) z.2)) = _
  simp_rw [heq, integral_const_mul]
  change _ * (∫ z : AddCircle (w*T) × AddCircle (w*T), _ ∂(volume : Measure (AddCircle (w*T))).prod volume) = _
  rw [integral_prod_mul
    (fun z : AddCircle (w*T) => (referenceUV_thetaCircle T
      (AddCircle.equivAddCircle (w*T) T (mul_pos hw hT).ne' hT.ne' z) : ℂ) * fourier (-p.1) z)
    (fun z : AddCircle (w*T) => (referenceUV_thetaCircle T
      (AddCircle.equivAddCircle (w*T) T (mul_pos hw hT).ne' hT.ne' z) : ℂ) * fourier (-p.2) z), h1, h1]
  unfold gaussianWeight
  rw [← mul_assoc]
  calc
    _ = (((w : ℂ)^2)⁻¹ * (w : ℂ)^2) * ((Real.pi : ℂ)⁻¹ *
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
      (Complex.exp (-((2 * Real.pi / T * p.1 : ℝ) : ℂ) ^ 2 / 4) *
       Complex.exp (-((2 * Real.pi / T * p.2 : ℝ) : ℂ) ^ 2 / 4)) := by ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hp, inv_mul_cancel₀ (pow_ne_zero 2 hwc)]; ring

/-- Fourier multiplier on the quotient, with `T = L / w` and
`w = s / √Δ`. -/
theorem referencePlanar_p115TorusPotential_fourier (s Δ T : ℝ)
    (hs : 0 < s) (hΔ : 0 < Δ) (hT : 0 < T)
    [Fact (0 < (s / Real.sqrt Δ) * T)] (p : ℤ × ℤ) :
    referenceUV_potentialFourier ((s / Real.sqrt Δ) * T)
      (referencePlanar_widthTorusPotential T (s / Real.sqrt Δ) hT
        (div_pos hs (Real.sqrt_pos.2 hΔ))) p = gaussianWeight T p :=
  referencePlanar_widthTorusPotential_fourier T (s / Real.sqrt Δ) hT
    (div_pos hs (Real.sqrt_pos.2 hΔ)) p

end TiltedIsing.Impl.RG
