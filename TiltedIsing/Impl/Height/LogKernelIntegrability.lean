-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.LogKernelFourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability of the logarithmic Fourier covariance

The cancellation at frequency zero removes the apparent inverse-square singularity in
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff SchwartzMap ComplexConjugate

namespace TiltedIsing.Impl.Height

/-- The frequency integrand before the factor `(2π)⁻²`, in the source Fourier convention. -/
noncomputable def logKernelSpectralIntegrand (f g : LogKernelPlane → ℝ)
    (p : LogKernelPlane) : ℂ :=
  logKernelFourierTransform f p * conj (logKernelFourierTransform g p) *
    ((‖p‖ ^ 2)⁻¹ : ℝ)

/-- Cancellation of two linearly vanishing Schwartz functions bounds their inverse-square
weighted product, including at the origin. -/
theorem logKernelSchwartz_product_bound (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (hG : G 0 = 0) (p : LogKernelPlane) :
    ‖F p * conj (G p) * ((‖p‖ ^ 2)⁻¹ : ℝ)‖ ≤
      (SchwartzMap.seminorm ℂ 0 1) F * (SchwartzMap.seminorm ℂ 0 1) G := by
  by_cases hp : p = 0
  · simp [hp, hF]
    positivity
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (‖p‖ ^ 2)⁻¹)]
  calc
    ‖F p‖ * ‖G p‖ * (‖p‖ ^ 2)⁻¹ ≤
        ((SchwartzMap.seminorm ℂ 0 1) F * ‖p‖) *
          ((SchwartzMap.seminorm ℂ 0 1) G * ‖p‖) * (‖p‖ ^ 2)⁻¹ := by
      gcongr
      · exact logKernelSchwartz_vanishes_linearly F hF p
      · exact logKernelSchwartz_vanishes_linearly G hG p
    _ = _ := by field_simp

/-- The inverse-square weighted product of two Schwartz functions vanishing at zero is
absolutely integrable. A bounded majorant suffices in the unit ball, and the integrable
Schwartz factor controls its complement. -/
theorem logKernelSchwartz_product_integrable (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (hG : G 0 = 0) :
    Integrable (fun p => F p * conj (G p) * ((‖p‖ ^ 2)⁻¹ : ℝ)) := by
  let C : ℝ := (SchwartzMap.seminorm ℂ 0 1) F * (SchwartzMap.seminorm ℂ 0 1) G
  let D : ℝ := (SchwartzMap.seminorm ℂ 0 0) G
  let B : Set LogKernelPlane := Metric.closedBall 0 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hball : Integrable (B.indicator (fun _ : LogKernelPlane => C)) := by
    exact (integrableOn_const (measure_closedBall_lt_top : volume B < ⊤).ne).integrable_indicator hB
  have hmajor : Integrable (fun p => B.indicator (fun _ => C) p + D * ‖F p‖) :=
    hball.add (F.integrable.norm.const_mul D)
  apply hmajor.mono'
  · exact ((F.continuous.measurable.mul (Complex.continuous_conj.comp G.continuous).measurable).mul
      (by fun_prop : Measurable (fun p : LogKernelPlane => (((‖p‖ ^ 2)⁻¹ : ℝ) : ℂ)))).aestronglyMeasurable
  · filter_upwards with p
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
      exact (logKernelSchwartz_product_bound F G hF hG p).trans
        (le_add_of_nonneg_right (mul_nonneg hD (norm_nonneg _)))
    · rw [Set.indicator_of_notMem hp, zero_add]
      have hr : 1 ≤ ‖p‖ := by
        have : ¬ ‖p‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
        exact le_of_lt (lt_of_not_ge this)
      have hi : (‖p‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hGbound : ‖G p‖ ≤ D := SchwartzMap.norm_le_seminorm ℂ G p
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (‖p‖ ^ 2)⁻¹)]
      calc
        ‖F p‖ * ‖G p‖ * (‖p‖ ^ 2)⁻¹ ≤ ‖F p‖ * D * 1 := by gcongr
        _ = D * ‖F p‖ := by ring

/-- The Fourier covariance in the source is a finite integral for all smooth, compactly
supported, integral-zero real tests (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem logKernelSpectralIntegrand_integrable (f g : LogKernelPlane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) :
    Integrable (logKernelSpectralIntegrand f g) := by
  have h := logKernelSchwartz_product_integrable
    (logKernelFourierSchwartz f hfc hf) (logKernelFourierSchwartz g hgc hg)
    (logKernelFourierSchwartz_zero f hfc hf hf0)
    (logKernelFourierSchwartz_zero g hgc hg hg0)
  change Integrable (fun p => logKernelFourierTransform f p *
    conj (logKernelFourierTransform g p) * ((‖p‖ ^ 2)⁻¹ : ℝ))
  simpa only [logKernelFourierSchwartz_apply] using h

/-- Integrating the heat multiplier in time gives the inverse-square multiplier at each
nonzero frequency. -/
theorem logKernel_heatMultiplier_integral (p : LogKernelPlane) (hp : p ≠ 0) :
    ∫ t in Set.Ioi 0, Real.exp (-t * ‖p‖ ^ 2) = (‖p‖ ^ 2)⁻¹ := by
  have hn : -(‖p‖ ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))
  simpa [mul_comm, neg_mul, div_eq_mul_inv] using integral_exp_mul_Ioi hn 0

/-- At each frequency, the product of two zero-at-zero Schwartz tests times the heat
multiplier is integrable in positive time. -/
theorem logKernelSchwartz_heatMultiplier_integrableOn (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (p : LogKernelPlane) :
    IntegrableOn (fun t => F p * conj (G p) * (Real.exp (-t * ‖p‖ ^ 2) : ℂ))
      (Set.Ioi 0) := by
  by_cases hp : p = 0
  · simp [hp, hF]
  have hn : -(‖p‖ ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))
  simpa [IntegrableOn, mul_comm, neg_mul] using
    (integrableOn_exp_mul_Ioi hn 0).ofReal.const_mul (F p * conj (G p))

/-- The norm integral in time is exactly the inverse-square weighted norm product. -/
theorem logKernelSchwartz_heatMultiplier_norm_integral (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (p : LogKernelPlane) :
    ∫ t in Set.Ioi 0, ‖F p * conj (G p) * (Real.exp (-t * ‖p‖ ^ 2) : ℂ)‖ =
      ‖F p * conj (G p) * ((‖p‖ ^ 2)⁻¹ : ℝ)‖ := by
  by_cases hp : p = 0
  · simp [hp, hF]
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul, logKernel_heatMultiplier_integral p hp,
    abs_of_nonneg (by positivity : 0 ≤ (‖p‖ ^ 2)⁻¹)]

/-- Absolute integrability on frequency × positive time, justifying the spectral Fubini
interchange in the heat-kernel representation. -/
theorem logKernelSchwartz_heatMultiplier_integrable (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (hG : G 0 = 0) :
    Integrable (fun q : LogKernelPlane × ℝ =>
      F q.1 * conj (G q.1) * (Real.exp (-q.2 * ‖q.1‖ ^ 2) : ℂ))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hmeas : Continuous (fun q : LogKernelPlane × ℝ =>
      F q.1 * conj (G q.1) * (Real.exp (-q.2 * ‖q.1‖ ^ 2) : ℂ)) := by
    exact ((F.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (G.continuous.comp continuous_fst))).mul (by fun_prop)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (logKernelSchwartz_heatMultiplier_integrableOn F G hF)
  · simpa only [logKernelSchwartz_heatMultiplier_norm_integral F G hF] using
      (logKernelSchwartz_product_integrable F G hF hG).norm

/-- The inverse-square spectral covariance is the positive-time integral of the
Gaussian-regularized spectral covariance; both iterated integrals are justified by absolute
integrability. -/
theorem logKernelSchwartz_heat_representation (F G : 𝓢(LogKernelPlane, ℂ))
    (hF : F 0 = 0) (hG : G 0 = 0) :
    (∫ p, F p * conj (G p) * ((‖p‖ ^ 2)⁻¹ : ℝ)) =
      ∫ t in Set.Ioi 0, ∫ p,
        F p * conj (G p) * (Real.exp (-t * ‖p‖ ^ 2) : ℂ) := by
  have heq (p : LogKernelPlane) :
      F p * conj (G p) * ((‖p‖ ^ 2)⁻¹ : ℝ) =
        ∫ t in Set.Ioi 0, F p * conj (G p) * (Real.exp (-t * ‖p‖ ^ 2) : ℂ) := by
    by_cases hp : p = 0
    · simp [hp, hF]
    rw [integral_const_mul, integral_complex_ofReal, logKernel_heatMultiplier_integral p hp]
  simp_rw [heq]
  exact integral_integral_swap (logKernelSchwartz_heatMultiplier_integrable F G hF hG)

/-- The heat representation in the unscaled Fourier convention of the source. -/
theorem logKernelSpectralIntegrand_heat_representation (f g : LogKernelPlane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) :
    (∫ p, logKernelSpectralIntegrand f g p) =
      ∫ t in Set.Ioi 0, ∫ p,
        logKernelFourierTransform f p * conj (logKernelFourierTransform g p) *
          (Real.exp (-t * ‖p‖ ^ 2) : ℂ) := by
  change (∫ p, logKernelFourierTransform f p * conj (logKernelFourierTransform g p) *
    ((‖p‖ ^ 2)⁻¹ : ℝ)) = _
  simpa only [logKernelFourierSchwartz_apply] using
    logKernelSchwartz_heat_representation
      (logKernelFourierSchwartz f hfc hf) (logKernelFourierSchwartz g hgc hg)
      (logKernelFourierSchwartz_zero f hfc hf hf0)
      (logKernelFourierSchwartz_zero g hgc hg hg0)

end TiltedIsing.Impl.Height

end
