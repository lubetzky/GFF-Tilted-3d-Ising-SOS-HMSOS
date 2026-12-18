-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.LogKernelGaussian
public import TiltedIsing.Impl.Height.LogKernelHeat

/-!
# The logarithmic kernel of the full-plane GFF

The heat-kernel proof of `thm:gff-limits#log-kernel-gff`
(Corollary 5.57 [`cor:height-covariance-limit`]), with the unscaled Fourier convention and the
frozen covariance normalization.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace TiltedIsing.Impl.Height

/-- Continuous difference kernels paired against compact tests are integrable. -/
theorem logKernel_continuous_pair_integrable (f g K : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hK : Continuous K)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun q : LogKernelPlane × LogKernelPlane => f q.1 * g q.2 * K (q.1 - q.2))
      (volume.prod volume) := by
  have hc : HasCompactSupport (fun q : LogKernelPlane × LogKernelPlane =>
      f q.1 * g q.2 * K (q.1 - q.2)) := by
    apply HasCompactSupport.intro (hfc.isCompact.prod hgc.isCompact)
    intro q hq
    by_cases hx : q.1 ∈ tsupport f
    · have hy : q.2 ∉ tsupport g := by simpa [hx] using hq
      simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul
    (hK.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport hc

/-- The fixed reference heat kernel integrates to zero against integral-zero tests. -/
theorem logKernel_heat_pair_centering (f g : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (t : ℝ) (z₀ : LogKernelPlane) :
    (∫ q : LogKernelPlane × LogKernelPlane,
      f q.1 * g q.2 *
        (logKernelHeatKernel t (q.1 - q.2) - logKernelHeatKernel t z₀)
        ∂volume.prod volume) =
      ∫ q : LogKernelPlane × LogKernelPlane,
        f q.1 * g q.2 * logKernelHeatKernel t (q.1 - q.2) ∂volume.prod volume := by
  have hK : Continuous (logKernelHeatKernel t) := by unfold logKernelHeatKernel; fun_prop
  have hint := logKernel_continuous_pair_integrable f g _ hf hg hK hfc hgc
  have hconst := ((hf.integrable_of_hasCompactSupport (μ := volume) hfc).mul_prod
    (hg.integrable_of_hasCompactSupport (μ := volume) hgc)).mul_const (logKernelHeatKernel t z₀)
  simp_rw [mul_sub]
  rw [integral_sub hint hconst, integral_mul_const, integral_prod_mul, hf0, zero_mul,
    zero_mul, sub_zero]

/-- The positive-time heat pairing equals the logarithmic kernel pairing. -/
theorem logKernel_heat_time_integral (f g : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) :
    (∫ t in Set.Ioi 0, ∫ x, ∫ y, f x * g y * logKernelHeatKernel t (x - y)) =
      ∫ x, ∫ y, f x * g y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) := by
  let z₀ : LogKernelPlane := EuclideanSpace.single 0 1
  have hz₀ : ‖z₀‖ = 1 := by simp [z₀]
  have h := logKernel_spatial_heat_integral f g hf hg hfc hgc z₀ hz₀
  simp_rw [logKernel_heat_pair_centering f g hf hg hfc hgc hf0] at h
  have hs : Integrable (fun q : LogKernelPlane × LogKernelPlane =>
      f q.1 * g q.2 * (-(2 * Real.pi)⁻¹ * Real.log ‖q.1 - q.2‖))
        (volume.prod volume) := by
    convert (logKernel_spatial_product_integrable f g hf hg hfc hgc).const_mul
      (-(2 * Real.pi)⁻¹) using 1
    ext q
    ring
  rw [integral_prod _ hs] at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  exact (integral_prod _ (logKernel_continuous_pair_integrable f g _ hf hg
    (by unfold logKernelHeatKernel; fun_prop) hfc hgc)).symm

/-- **The logarithmic kernel identity for the full-plane GFF**, node
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]).
The source Fourier transform uses `exp(-i⟪p,x⟫)` and the frequency measure is `dp/(2π)²`.
Both tests are genuinely smooth (`ContDiff ℝ ∞`), compactly supported, and of integral zero. -/
theorem gffLimits_logKernelGff (f g : LogKernelPlane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) :
    (∫ p, logKernelSpectralIntegrand f g p) / ((2 * Real.pi) ^ 2 : ℂ) =
      ((∫ x, ∫ y, f x * g y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖)) : ℝ) := by
  rw [logKernelSpectralIntegrand_heat_representation f g hf hg hfc hgc hf0 hg0]
  have heq :
      (∫ t in Set.Ioi 0, ∫ p,
        logKernelFourierTransform f p * conj (logKernelFourierTransform g p) *
          (Real.exp (-t * ‖p‖ ^ 2) : ℂ)) =
        ((2 * Real.pi) ^ 2 : ℂ) *
          (∫ t in Set.Ioi 0, ∫ x, ∫ y, f x * g y * logKernelHeatKernel t (x - y) : ℝ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      logKernel_gaussian_pairing f g hf hg hfc hgc ht
  rw [heq, logKernel_heat_time_integral f g hf.continuous hg.continuous hfc hgc hf0]
  have hn : ((2 * Real.pi) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero))
  exact mul_div_cancel_left₀ _ hn

/-- The logarithmic identity in exactly the frozen covariance form, at scale one and
the identity linear map. -/
theorem gffLimits_logKernelGff_frozen (f g : LogKernelPlane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) :
    (∫ p, logKernelSpectralIntegrand f g p) / ((2 * Real.pi) ^ 2 : ℂ) =
      (TiltedIsing.gffCovariance 1 (LinearEquiv.refl ℝ LogKernelPlane) f g : ℂ) := by
  simpa only [TiltedIsing.gffCovariance, one_pow, one_mul, LinearEquiv.refl_apply] using
    gffLimits_logKernelGff f g hf hg hfc hgc hf0 hg0

end TiltedIsing.Impl.Height

end
