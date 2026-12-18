-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGaussianMultiplier
import Mathlib.Tactic

/-! # Fourier multiplier on the actual quotient

The periodized width is `s / √Δ` and the quotient side is `w * T`.
The two components below are the Fourier momenta on that quotient.
-/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.GMT20Parameters

/-- The actual quotient Fourier coefficient is the multiplier evaluated
at the norm of the adapted momentum `s * k`. -/
theorem referencePlanar_p115TorusPotential_fourier_momentum
    (s Δ T : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hT : 0 < T)
    [Fact (0 < (s / Real.sqrt Δ) * T)] (p : ℤ × ℤ) :
    let w := s / Real.sqrt Δ
    let k₁ := 2 * Real.pi / (w * T) * p.1
    let k₂ := 2 * Real.pi / (w * T) * p.2
    referenceUV_potentialFourier (w * T)
      (referencePlanar_widthTorusPotential T w hT (div_pos hs (Real.sqrt_pos.2 hΔ))) p =
      (Real.exp (-(s * Real.sqrt (k₁^2 + k₂^2) / Real.sqrt Δ)^2 / 4) : ℂ) := by
  dsimp only
  rw [referencePlanar_p115TorusPotential_fourier s Δ T hs hΔ hT p]
  unfold gaussianWeight
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have hr : Real.sqrt ( (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.1 : ℝ))^2 +
      (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.2 : ℝ))^2) ^ 2 =
      (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.1 : ℝ))^2 +
      (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.2 : ℝ))^2 :=
    Real.sq_sqrt (by positivity)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hd0 : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hΔ)
  have ht0 : T ≠ 0 := ne_of_gt hT
  have he : -(2 * Real.pi / T * (p.1 : ℝ))^2 / 4 +
      -(2 * Real.pi / T * (p.2 : ℝ))^2 / 4 =
      -(s * Real.sqrt ((2 * Real.pi / (s / Real.sqrt Δ * T) * (p.1 : ℝ))^2 +
        (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.2 : ℝ))^2) / Real.sqrt Δ)^2 / 4 := by
    have hp : (s * Real.sqrt ((2 * Real.pi / (s / Real.sqrt Δ * T) * (p.1 : ℝ))^2 +
        (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.2 : ℝ))^2) / Real.sqrt Δ)^2 =
        s^2 * ((2 * Real.pi / (s / Real.sqrt Δ * T) * (p.1 : ℝ))^2 +
        (2 * Real.pi / (s / Real.sqrt Δ * T) * (p.2 : ℝ))^2) / (Real.sqrt Δ)^2 := by
      rw [div_pow, mul_pow, hr]
    rw [hp]
    field_simp
    <;> ring
  exact_mod_cast he

/-- The finite interaction with the actual periodized Gaussian has exactly
 the physical multiplier on every momentum mode. -/
theorem referencePlanar_p115TorusPotential_finiteInteraction
    (s Δ T : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hT : 0 < T)
    [Fact (0 < (s / Real.sqrt Δ) * T)] (N : ℕ) (g : ℂ) :
    let w := s / Real.sqrt Δ
    let hL := mul_pos (div_pos hs (Real.sqrt_pos.2 hΔ)) hT
    referenceDensityTorusInteraction (w*T) hL N g
      (referenceUV_potentialFourier (w*T)
        (referencePlanar_widthTorusPotential T w hT (div_pos hs (Real.sqrt_pos.2 hΔ)))) =
    referenceDensityTorusInteraction (w*T) hL N g
      (fun p => (Real.exp (-(s * Real.sqrt
        ((2 * Real.pi / (w*T) * (p.1 : ℝ))^2 +
         (2 * Real.pi / (w*T) * (p.2 : ℝ))^2) / Real.sqrt Δ)^2 / 4) : ℂ)) := by
  dsimp only
  congr 1
  funext p
  exact referencePlanar_p115TorusPotential_fourier_momentum s Δ T hs hΔ hT p

end TiltedIsing.Impl.RG
