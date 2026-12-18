-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.LogKernelIntegrability

/-!
# Gaussian regularization of the logarithmic covariance

The fixed-time Fourier identity in the heat-kernel proof of
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace TiltedIsing.Impl.Height

/-- The unit-modulus Fourier phase in the source convention. -/
noncomputable def logKernelPhase (p x : LogKernelPlane) : ℂ :=
  Complex.exp (-((inner ℝ p x : ℝ) : ℂ) * Complex.I)

theorem logKernelPhase_continuous :
    Continuous (fun q : LogKernelPlane × LogKernelPlane => logKernelPhase q.1 q.2) := by
  unfold logKernelPhase
  fun_prop

theorem logKernelPhase_norm (p x : LogKernelPlane) : ‖logKernelPhase p x‖ = 1 := by
  simp [logKernelPhase, Complex.norm_exp]

theorem logKernelPhase_sub (p x y : LogKernelPlane) :
    logKernelPhase p (x - y) = logKernelPhase p x * conj (logKernelPhase p y) := by
  simp only [logKernelPhase, ← Complex.exp_conj, inner_sub_right, Complex.ofReal_sub,
    map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem logKernelFourierTransform_norm_le (f : LogKernelPlane → ℝ) (p : LogKernelPlane) :
    ‖logKernelFourierTransform f p‖ ≤ ∫ x, ‖f x‖ := by
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  change ‖logKernelPhase p x * (f x : ℂ)‖ = ‖f x‖
  rw [norm_mul, logKernelPhase_norm, one_mul, Complex.norm_real]

/-- Fourier pairing against an integrable frequency weight, with a fully justified Fubini
interchange. -/
theorem logKernelFourierTransform_weight_pairing (f : LogKernelPlane → ℝ)
    (a : LogKernelPlane → ℂ) (hf : Integrable f) (ha : Integrable a) :
    (∫ p, logKernelFourierTransform f p * a p) =
      ∫ x, (f x : ℂ) * ∫ p, logKernelPhase p x * a p := by
  have hint : Integrable (fun q : LogKernelPlane × LogKernelPlane =>
      logKernelPhase q.1 q.2 * (f q.2 : ℂ) * a q.1) := by
    apply (ha.norm.mul_prod hf.norm).mono'
    · exact ((logKernelPhase_continuous.aestronglyMeasurable.mul
        hf.ofReal.aestronglyMeasurable.comp_snd).mul ha.aestronglyMeasurable.comp_fst)
    · filter_upwards with q
      simp only [norm_mul, logKernelPhase_norm, Complex.norm_real, one_mul]
      exact le_of_eq (mul_comm _ _)
  calc
    (∫ p, logKernelFourierTransform f p * a p) =
        ∫ p, ∫ x, logKernelPhase p x * (f x : ℂ) * a p := by
      simp only [logKernelFourierTransform, logKernelPhase, integral_mul_const]
    _ = ∫ x, ∫ p, logKernelPhase p x * (f x : ℂ) * a p := integral_integral_swap hint
    _ = _ := by
      congr 1
      funext x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      ring

/-- Two Fourier tests paired against an integrable weight give the corresponding spatial
kernel, with `x-y` fixed by the complex conjugate on the second transform. -/
theorem logKernelFourierTransform_product_weight_pairing (f g : LogKernelPlane → ℝ)
    (a : LogKernelPlane → ℂ) (hf : Integrable f) (hg : Integrable g)
    (hgcont : Continuous (logKernelFourierTransform g)) (ha : Integrable a) :
    (∫ p, logKernelFourierTransform f p * conj (logKernelFourierTransform g p) * a p) =
      ∫ x, ∫ y, (f x : ℂ) * (g y : ℂ) *
        ∫ p, logKernelPhase p (x - y) * a p := by
  have hga : Integrable (fun p => conj (logKernelFourierTransform g p) * a p) := by
    apply (ha.norm.const_mul (∫ y, ‖g y‖)).mono'
    · exact (Complex.continuous_conj.comp hgcont).aestronglyMeasurable.mul
        ha.aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (logKernelFourierTransform_norm_le g p) (norm_nonneg _)
  simp_rw [mul_assoc]
  rw [logKernelFourierTransform_weight_pairing f _ hf hga]
  apply integral_congr_ae
  filter_upwards with x
  have hint : Integrable (fun q : LogKernelPlane × LogKernelPlane =>
      logKernelPhase q.1 x * conj (logKernelPhase q.1 q.2 * (g q.2 : ℂ)) * a q.1) := by
    apply (ha.norm.mul_prod hg.norm).mono'
    · exact (((logKernelPhase_continuous.comp
          (continuous_fst.prodMk continuous_const)).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (logKernelPhase_continuous.aestronglyMeasurable.mul
            hg.ofReal.aestronglyMeasurable.comp_snd))).mul ha.aestronglyMeasurable.comp_fst)
    · filter_upwards with q
      simp [logKernelPhase_norm, mul_comm]
  have heq : (∫ p, logKernelPhase p x *
      (conj (logKernelFourierTransform g p) * a p)) =
        ∫ y, (g y : ℂ) * ∫ p, logKernelPhase p (x - y) * a p := by
    calc
      _ = ∫ p, ∫ y, logKernelPhase p x *
          conj (logKernelPhase p y * (g y : ℂ)) * a p := by
        simp only [logKernelFourierTransform, logKernelPhase, ← integral_conj,
          integral_mul_const, integral_const_mul, mul_assoc]
      _ = ∫ y, ∫ p, logKernelPhase p x *
          conj (logKernelPhase p y * (g y : ℂ)) * a p := integral_integral_swap hint
      _ = _ := by
        congr 1
        funext y
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with p
        simp only [logKernelPhase_sub, map_mul, Complex.conj_ofReal]
        ring
  rw [heq, ← integral_const_mul]

/-- The Gaussian frequency weight is integrable at every positive time. -/
theorem logKernel_gaussianWeight_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : LogKernelPlane => (Real.exp (-t * ‖p‖ ^ 2) : ℂ)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := LogKernelPlane) (b := (t : ℂ)) (by simpa using ht) 0 0
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp] using h

/-- The Fourier integral of the Gaussian weight has exactly the heat-kernel normalization
`(2π)² h_t(z)`. -/
theorem logKernel_gaussianWeight_phase_integral {t : ℝ} (ht : 0 < t)
    (z : LogKernelPlane) :
    (∫ p, logKernelPhase p z * (Real.exp (-t * ‖p‖ ^ 2) : ℂ)) =
      ((2 * Real.pi) ^ 2 * logKernelHeatKernel t z : ℝ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := LogKernelPlane) (b := (t : ℂ)) (by simpa using ht) (-Complex.I) z
  have hexp (p : LogKernelPlane) :
      logKernelPhase p z * (Real.exp (-t * ‖p‖ ^ 2) : ℂ) =
        Complex.exp (-(t : ℂ) * ‖p‖ ^ 2 + -Complex.I * inner ℝ z p) := by
    rw [logKernelPhase, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm p z]
    push_cast
    congr 1
    ring
  simp_rw [hexp]
  rw [h]
  have hdim : (Module.finrank ℝ LogKernelPlane : ℂ) / 2 = 1 := by
    simp [LogKernelPlane]
  rw [hdim, Complex.cpow_one]
  have he : (-Complex.I) ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (t : ℂ)) =
      (-(‖z‖ ^ 2 / 4) / t : ℝ) := by
    push_cast
    simp only [neg_sq, Complex.I_sq]
    field_simp
  rw [he, ← Complex.ofReal_exp]
  rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  simp only [logKernelHeatKernel]
  field_simp
  norm_num

/-- At fixed positive time, Gaussian regularization identifies the Fourier covariance with
the spatial heat kernel. This is the Parseval step in the source normalization. -/
theorem logKernel_gaussian_pairing (f g : LogKernelPlane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    (∫ p, logKernelFourierTransform f p * conj (logKernelFourierTransform g p) *
      (Real.exp (-t * ‖p‖ ^ 2) : ℂ)) =
        ((2 * Real.pi) ^ 2 *
          ∫ x, ∫ y, f x * g y * logKernelHeatKernel t (x - y) : ℝ) := by
  have hgcont : Continuous (logKernelFourierTransform g) := by
    have heq : logKernelFourierTransform g = logKernelFourierSchwartz g hgc hg := by
      funext p
      exact (logKernelFourierSchwartz_apply g hgc hg p).symm
    rw [heq]
    exact SchwartzMap.continuous _
  rw [logKernelFourierTransform_product_weight_pairing f g _
    (hf.continuous.integrable_of_hasCompactSupport hfc)
    (hg.continuous.integrable_of_hasCompactSupport hgc)
    hgcont (logKernel_gaussianWeight_integrable ht)]
  simp_rw [logKernel_gaussianWeight_phase_integral ht]
  rw [← integral_const_mul]
  simp only [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  push_cast
  ring

end TiltedIsing.Impl.Height

end
