-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TiltedIsing.Frozen.Defs.GffCovariance

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier convention for the two dimensional logarithmic kernel

This module records the source convention for the Fourier transform used in
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]), and its relation to
Mathlib's `Real.fourierIntegral` convention.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap Topology

namespace TiltedIsing.Impl.Height

abbrev LogKernelPlane := EuclideanSpace ℝ (Fin 2)

/-- The unscaled Fourier transform `∫ exp(-i⟪p,x⟫) f(x) dx` used in the source identity
(`thm:gff-limits#log-kernel-gff`, Corollary 5.57 [`cor:height-covariance-limit`]). -/
noncomputable def logKernelFourierTransform (f : LogKernelPlane → ℝ)
    (p : LogKernelPlane) : ℂ :=
  ∫ x, Complex.exp (-((inner ℝ p x : ℝ) : ℂ) * Complex.I) * (f x : ℂ)

/-- The source Fourier convention is Mathlib's `𝓕` evaluated at `p/(2π)`, since Mathlib uses
`exp(-2π i⟪x,ξ⟫)`. -/
theorem logKernelFourierTransform_eq_mathlib (f : LogKernelPlane → ℝ)
    (p : LogKernelPlane) :
    logKernelFourierTransform f p = 𝓕 (fun x : LogKernelPlane => (f x : ℂ))
      (((2 * Real.pi)⁻¹) • p) := by
  unfold logKernelFourierTransform
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  congr 1
  have hinner : inner ℝ x (((2 * Real.pi)⁻¹) • p) =
      inner ℝ p x / (2 * Real.pi) := by
    rw [real_inner_comm x p]
    simp [inner_smul_right, div_eq_mul_inv]
    ring
  rw [hinner]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

/-- At zero, the source Fourier transform is the integral of the test function. -/
theorem logKernelFourierTransform_zero (f : LogKernelPlane → ℝ) :
    logKernelFourierTransform f 0 = (∫ x, f x) := by
  simp [logKernelFourierTransform, Complex.exp_zero, integral_complex_ofReal]

/-- The source Fourier transform of a real test function is even under complex conjugation,
with simultaneous sign reversal of the frequency. -/
theorem logKernelFourierTransform_neg (f : LogKernelPlane → ℝ)
    (p : LogKernelPlane) :
    logKernelFourierTransform f (-p) = star (logKernelFourierTransform f p) := by
  unfold logKernelFourierTransform
  change (∫ x, Complex.exp (-↑(inner ℝ (-p) x) * Complex.I) * (f x : ℂ)) =
    conj (∫ x, Complex.exp (-↑(inner ℝ p x) * Complex.I) * (f x : ℂ))
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [inner_neg_left, ← Complex.exp_conj]

/-- The source transform of a smooth compactly supported test is a Schwartz function. The
rescaling by `(2π)⁻¹` converts Mathlib's Fourier convention to the source convention. -/
noncomputable def logKernelFourierSchwartz (f : LogKernelPlane → ℝ)
    (hcompact : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) : 𝓢(LogKernelPlane, ℂ) := by
  let fSchwartz : 𝓢(LogKernelPlane, ℂ) :=
    (hcompact.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
  let scale : LogKernelPlane ≃L[ℝ] LogKernelPlane :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := LogKernelPlane))
      (Units.mk0 ((2 * Real.pi)⁻¹) (by
      exact inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  exact SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale
    (SchwartzMap.fourierTransformCLM ℂ fSchwartz)

/-- The Schwartz representative agrees pointwise with the source Fourier integral. -/
theorem logKernelFourierSchwartz_apply (f : LogKernelPlane → ℝ)
    (hcompact : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (p : LogKernelPlane) :
    logKernelFourierSchwartz f hcompact hsmooth p = logKernelFourierTransform f p := by
  rw [logKernelFourierTransform_eq_mathlib]
  simp only [logKernelFourierSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  congr 1

/-- Zero integral tests have zero source Fourier transform at the origin. -/
theorem logKernelFourierSchwartz_zero (f : LogKernelPlane → ℝ)
    (hcompact : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    (hzero : ∫ x, f x = 0) : logKernelFourierSchwartz f hcompact hsmooth 0 = 0 := by
  rw [logKernelFourierSchwartz_apply, logKernelFourierTransform_zero]
  exact_mod_cast hzero

/-- A Schwartz function that vanishes at zero grows at most linearly near zero; the bound here
holds globally by the uniform Schwartz seminorm bound on its derivative. -/
theorem logKernelSchwartz_vanishes_linearly (F : 𝓢(LogKernelPlane, ℂ)) (hF : F 0 = 0)
    (p : LogKernelPlane) :
    ‖F p‖ ≤ (SchwartzMap.seminorm ℂ 0 1) F * ‖p‖ := by
  have hdiff : ∀ x ∈ (Set.univ : Set LogKernelPlane), DifferentiableAt ℝ F x := by
    intro x _
    exact (F.smooth ⊤).differentiable (by simp) x
  have hbound : ∀ x ∈ (Set.univ : Set LogKernelPlane),
      ‖fderiv ℝ F x‖ ≤ (SchwartzMap.seminorm ℂ 0 1) F := by
    intro x _
    rw [← norm_iteratedFDeriv_one]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ F 1 x
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (x := (0 : LogKernelPlane)) (y := p) (Set.mem_univ 0) (Set.mem_univ p)
  simpa [hF] using hmv

/-- Away from the origin, the second spatial Schwartz seminorm gives quadratic decay. -/
theorem logKernelSchwartz_decay_two (F : 𝓢(LogKernelPlane, ℂ))
    {p : LogKernelPlane} (hp : p ≠ 0) :
    ‖F p‖ ≤ (SchwartzMap.seminorm ℂ 2 0) F * (‖p‖ ^ 2)⁻¹ := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 p
  have hdiv : ‖F p‖ ≤ (SchwartzMap.seminorm ℂ 2 0) F / ‖p‖ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa [mul_comm] using hdecay)
  simpa [div_eq_mul_inv] using hdiv

/-- The exponential difference quotient appearing in Frullani's formula. -/
noncomputable def logKernelFrullaniIntegrand (a b x : ℝ) : ℝ :=
  x⁻¹ * (Real.exp (-a * x) - Real.exp (-b * x))

/-- An exponential difference quotient is an interval integral. This also gives its continuous
extension at the origin. -/
theorem logKernelFrullaniIntegrand_eq_intervalIntegral {a b x : ℝ} (hx : x ≠ 0) :
    logKernelFrullaniIntegrand a b x = ∫ t in a..b, Real.exp (-t * x) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => -(Real.exp (-u * x) / x))
      (Real.exp (-t * x)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => -u * x) (-x) t := by
      simpa [neg_mul] using (hasDerivAt_id t).neg.mul_const x
    have hexp := hlin.exp
    have hdiv := hexp.div_const x
    have hneg := hdiv.neg
    convert hneg using 1; field_simp [hx]
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t * x)) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t * x))).intervalIntegrable
      (μ := volume) a b
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) hint
  rw [logKernelFrullaniIntegrand]
  rw [hcalc]
  field_simp [hx]
  ring

/-- A positive-frequency exponential difference quotient is dominated by an integrable
exponential. -/
theorem logKernelFrullaniIntegrand_bound {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    ‖logKernelFrullaniIntegrand a b x‖ ≤
      |b - a| * Real.exp (-(min a b / 2) * x) := by
  rw [logKernelFrullaniIntegrand_eq_intervalIntegral (ne_of_gt hx)]
  let m : ℝ := min a b
  have hm : 0 < m := by dsimp [m]; exact lt_min ha hb
  have hbound : ∀ t ∈ Set.uIoc a b, ‖Real.exp (-t * x)‖ ≤ Real.exp (-m * x) := by
    intro t ht
    have hmt : m ≤ t := by
      dsimp [m]
      exact Set.uIoc_subset_uIcc ht |>.1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hmt (le_of_lt hx)
    nlinarith
  calc
    ‖∫ t in a..b, Real.exp (-t * x)‖ ≤ Real.exp (-m * x) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |b - a| * Real.exp (-m * x) := by ring
    _ ≤ |b - a| * Real.exp (-(m / 2) * x) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_pos hm hx]
    _ = |b - a| * Real.exp (-(min a b / 2) * x) := by rfl

/-- The positive-axis Frullani integrand is integrable. -/
theorem logKernelFrullaniIntegrand_integrableOn (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (logKernelFrullaniIntegrand a b) (Set.Ioi 0) := by
  let m : ℝ := min a b
  have hm : 0 < m := by dsimp [m]; exact lt_min ha hb
  have hbase : IntegrableOn (fun x : ℝ => |b - a| * Real.exp (-(m / 2) * x))
      (Set.Ioi 0) := by
    have hneg : -(m / 2) < 0 := by nlinarith [hm]
    simpa [IntegrableOn, mul_comm] using
      (integrableOn_exp_mul_Ioi (a := -(m / 2)) hneg 0).const_mul |b - a|
  apply hbase.mono'
  · have hmeas : Measurable (logKernelFrullaniIntegrand a b) := by
      change Measurable (fun x : ℝ => x⁻¹ * (Real.exp (-a * x) - Real.exp (-b * x)))
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    simpa [m, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
      using logKernelFrullaniIntegrand_bound ha hb hx'

/-- The required Frullani formula after the reciprocal substitution `u = 1/t`, proved from
Frullani's theorem and `integral_comp_rpow_Ioi` (`thm:gff-limits#log-kernel-gff`, Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem logKernelFrullani_reciprocal_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi 0, t⁻¹ * (Real.exp (-a / t) - Real.exp (-b / t)) =
      Real.log (b / a) := by
  let g : ℝ → ℝ := logKernelFrullaniIntegrand a b
  have hsubst := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
  have hsource : ∀ t ∈ Set.Ioi (0 : ℝ),
      |(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)) =
        t⁻¹ * (Real.exp (-a / t) - Real.exp (-b / t)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hrpow : t ^ ((-1 : ℝ) - 1) = (t ^ (2 : ℝ))⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num]
      exact Real.rpow_neg (le_of_lt htpos) (2 : ℝ)
    rw [hrpow]
    simp only [abs_of_neg (by norm_num : (-1 : ℝ) < 0), Real.rpow_neg_one,
      g, logKernelFrullaniIntegrand, neg_neg, inv_inv,
      div_eq_mul_inv, neg_mul]
    field_simp [htpos.ne']
    exact congrArg (fun q : ℝ => q *
      (Real.exp (-(a / t)) - Real.exp (-(b / t)))) (Real.rpow_natCast t 2).symm
  have hfrullani :
      ∫ x in Set.Ioi 0, g x = Real.log (b / a) := by
    have hloc : LocallyIntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by fun_prop
      exact hcont.locallyIntegrableOn measurableSet_Ioi
    have hzero : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous (fun x : ℝ => Real.exp (-x)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have htop : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hfun : (fun x : ℝ => x⁻¹ *
        (Real.exp (-(a * x)) - Real.exp (-(b * x)))) =
          logKernelFrullaniIntegrand a b := by
      funext x
      simp [logKernelFrullaniIntegrand, neg_mul]
    have hint : IntegrableOn (fun x : ℝ => x⁻¹ *
        (Real.exp (-(a * x)) - Real.exp (-(b * x)))) (Set.Ioi 0) := by
      rw [hfun]
      exact logKernelFrullaniIntegrand_integrableOn a b ha hb
    have hF : ∫ x in Set.Ioi 0, x⁻¹ •
        (Real.exp (-(a * x)) - Real.exp (-(b * x))) = Real.log (b / a) := by
      simpa using Frullani.integral_Ioi_eq hloc ha hb hzero htop (by
        simpa [smul_eq_mul] using hint)
    simpa [g, logKernelFrullaniIntegrand, smul_eq_mul, neg_mul, mul_comm] using hF
  calc
    ∫ t in Set.Ioi 0, t⁻¹ * (Real.exp (-a / t) - Real.exp (-b / t)) =
        ∫ t in Set.Ioi 0,
          |(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1) * g (t ^ (-1 : ℝ)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro t ht
            exact (hsource t ht).symm
    _ = ∫ x in Set.Ioi 0, g x := by simpa [smul_eq_mul] using hsubst
    _ = Real.log (b / a) := hfrullani

/-- The two-dimensional heat kernel with covariance `2t I`, written with the normalization used
in the logarithmic Green kernel. -/
noncomputable def logKernelHeatKernel (t : ℝ) (z : LogKernelPlane) : ℝ :=
  (4 * Real.pi)⁻¹ * (t⁻¹ * Real.exp (-(‖z‖ ^ 2 / 4) / t))

/-- Subtracting two heat kernels removes the divergent additive constant in their time integrals.
The identity follows from Frullani's formula; the hypotheses exclude the logarithmic singularity. -/
theorem logKernelHeatKernelDifference_integral (z z₀ : LogKernelPlane)
    (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) :
    ∫ t in Set.Ioi 0, (logKernelHeatKernel t z - logKernelHeatKernel t z₀) =
      -(2 * Real.pi)⁻¹ * Real.log (‖z‖ / ‖z₀‖) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr₀ : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have ha : 0 < ‖z‖ ^ 2 / 4 := by positivity
  have hb : 0 < ‖z₀‖ ^ 2 / 4 := by positivity
  have hkernel : ∀ t : ℝ,
      logKernelHeatKernel t z - logKernelHeatKernel t z₀ =
        (4 * Real.pi)⁻¹ * (t⁻¹ *
          (Real.exp (-(‖z‖ ^ 2 / 4) / t) - Real.exp (-(‖z₀‖ ^ 2 / 4) / t))) := by
    intro t
    simp [logKernelHeatKernel]
    ring
  calc
    ∫ t in Set.Ioi 0, (logKernelHeatKernel t z - logKernelHeatKernel t z₀) =
        (4 * Real.pi)⁻¹ *
          ∫ t in Set.Ioi 0, t⁻¹ *
            (Real.exp (-(‖z‖ ^ 2 / 4) / t) - Real.exp (-(‖z₀‖ ^ 2 / 4) / t)) := by
              rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hkernel t),
                integral_const_mul]
    _ = (4 * Real.pi)⁻¹ * Real.log ((‖z₀‖ ^ 2 / 4) / (‖z‖ ^ 2 / 4)) := by
          rw [logKernelFrullani_reciprocal_integral ha hb]
    _ = -(2 * Real.pi)⁻¹ * Real.log (‖z‖ / ‖z₀‖) := by
          have hratio : (‖z₀‖ ^ 2 / 4) / (‖z‖ ^ 2 / 4) = (‖z₀‖ / ‖z‖) ^ 2 := by
            field_simp
          rw [hratio, pow_two, Real.log_mul (ne_of_gt (div_pos hr₀ hr))
            (ne_of_gt (div_pos hr₀ hr)), Real.log_div hr₀.ne' hr.ne',
            Real.log_div hr.ne' hr₀.ne']
          field_simp
          ring

end TiltedIsing.Impl.Height

end
