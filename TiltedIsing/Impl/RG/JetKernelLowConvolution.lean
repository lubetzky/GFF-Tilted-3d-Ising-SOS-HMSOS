-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPairing
public import TiltedIsing.Impl.RG.JetKernelSamplingMeasure
import Mathlib.Tactic

/-!
# Smooth spectral filters on arbitrary low functions

This module provides ingredients for summation by parts and for the pairing lemma. The first spectral measure need not
have a Lebesgue density: a smooth central-chart multiplier acts by
an absolutely convergent lattice convolution at every real point.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- A smooth spectral multiplier acts by convolution on every actual
low function, including one with an atomic or singular spectrum. -/
theorem JetLowFunction.smoothFilter_hasSum {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hR : R ≤ Real.pi)
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ))
      (∫ q, f (jetSignedCoordinates α q) *
        Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q z : ℝ) : ℂ)) *
          φ.density q ∂φ.spectralMeasure) := by
  let F := fun q : ℝ × ℝ => f q *
    Complex.exp (Complex.I * (momentumPairing q (z.re, z.im) : ℂ))
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (momentumPairing q (z.re, z.im) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))
  have hF : ContDiff ℝ ∞ F := hf.mul (contDiff_const.mul hp).cexp
  have hFz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) →
      infraredUnitChart F x = 0 := by
    intro x hx
    change infraredUnitChart f x * _ = 0
    rw [hz x hx, zero_mul]
  have hQ : Measurable (jetSignedCoordinates α) := by
    unfold jetSignedCoordinates
    fun_prop
  have hh := jetDensity_measure_pairing_low F hF hFz
    (jetSignedCoordinates α) hQ φ.spectralMeasure φ.density φ.density_integrable
    (by filter_upwards [φ.support] with q hq
        exact (jetSignedCoordinates_norm_le α q).trans (hq.trans hR))
  have he (y : Fin 2 → ℤ) :
      (∫ q, Complex.exp (Complex.I * (momentumPairing (jetSignedCoordinates α q)
        ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * φ.density q ∂φ.spectralMeasure) =
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ) := by
    rw [φ.value_eq_integral_phase]
    congr 1
    funext q
    rw [← jetSignedCoordinates_pairing]
  simp_rw [he] at hh
  have hcoeff (y : Fin 2 → ℤ) :
      shellInverseFourierInterpolation F (-(y 0 : ℝ), -(y 1 : ℝ)) =
        shellInverseFourierInterpolation f
          ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) := by
    rw [jetInverseFourier_phase_shift]
    rfl
  simp_rw [hcoeff] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards with q
  dsimp only [F]
  rw [jetSignedCoordinates_pairing]

/-- A multiplier vanishing on the spectral measure annihilates the
low function by an actual convergent lattice convolution. -/
theorem JetLowFunction.smoothFilter_hasSum_zero_of_ae_zero {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hR : R ≤ Real.pi)
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hzero : ∀ᵐ q ∂φ.spectralMeasure, f (jetSignedCoordinates α q) = 0)
    (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) 0 := by
  have hh := φ.smoothFilter_hasSum hR f hf hz z
  have he : (∫ q, f (jetSignedCoordinates α q) *
      Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q z : ℝ) : ℂ)) *
        φ.density q ∂φ.spectralMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with q hq
    rw [hq, zero_mul, zero_mul]
    rfl
  rwa [he] at hh

end TiltedIsing.Impl.RG
