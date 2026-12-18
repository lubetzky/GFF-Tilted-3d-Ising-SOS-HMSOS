-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenCycle
public import TiltedIsing.Impl.RG.ReferenceDensityCauchySubordination
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Two-dimensional heat-kernel Fourier transform

This is the Gaussian transform used in the heat-kernel representation of the planar Cauchy
kernel (§5.7.3 [`sec:height-gaussianity`]). It fixes the repository's phase convention
`exp(-i k·x)` and the Gaussian exponent `-|k|² s`.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform InnerProductSpace RealInnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The Gaussian in the heat-time representation of the Cauchy kernel. -/
@[expose] noncomputable def referenceDensityHeatGaussian (s : ℝ)
    (q : ReferenceDensityGreenPlane) : ℂ :=
  Complex.exp (-(s : ℂ) * (‖q‖ : ℝ) ^ 2)

/-- The heat Gaussian has the following Fréchet derivative. -/
theorem referenceDensityHeatGaussian_hasFDerivAt (s : ℝ) (q : ReferenceDensityGreenPlane) :
    HasFDerivAt (referenceDensityHeatGaussian s)
      ((-2 * (s : ℂ) * referenceDensityHeatGaussian s q) •
        (Complex.ofRealCLM.comp (innerSL ℝ q))) q := by
  have hsquare : HasFDerivAt (fun y : ReferenceDensityGreenPlane => ‖y‖ ^ 2)
      (2 • innerSL ℝ q) q := (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have hreal : HasFDerivAt (fun y : ReferenceDensityGreenPlane => ((‖y‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (2 • innerSL ℝ q)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q hsquare
  have hscaled : HasFDerivAt
      (fun y : ReferenceDensityGreenPlane => -(s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))
      (-(s : ℂ) • (Complex.ofRealCLM.comp (2 • innerSL ℝ q))) q :=
    hreal.const_mul (-(s : ℂ))
  have h := hscaled.cexp
  have hfun : (fun y : ReferenceDensityGreenPlane =>
      Complex.exp (-(s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) = referenceDensityHeatGaussian s := by
    funext y
    simp [referenceDensityHeatGaussian]
  rw [hfun] at h
  have hcomp : Complex.ofRealCLM.comp (2 • innerSL ℝ q) =
      (2 : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ q)) := by
    ext v
    simp [innerSL_apply_apply]
  rw [hcomp] at h
  convert h using 1
  simp only [smul_smul, Complex.ofReal_pow, referenceDensityHeatGaussian]
  ring_nf

/-- Differentiating the heat Gaussian in a spatial direction inserts the corresponding momentum
coordinate. This is the derivative identity used to Fourier transform the conjugate chiral symbol. -/
theorem referenceDensityHeatGaussian_fderiv (s : ℝ) (q : ReferenceDensityGreenPlane) :
    fderiv ℝ (referenceDensityHeatGaussian s) q =
      (-2 * (s : ℂ) * referenceDensityHeatGaussian s q) •
        (Complex.ofRealCLM.comp (innerSL ℝ q)) :=
  (referenceDensityHeatGaussian_hasFDerivAt s q).fderiv

/-- A positive-time heat Gaussian has an integrable first radial moment. -/
theorem referenceDensityHeatGaussian_firstMoment_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ReferenceDensityGreenPlane =>
      ‖q‖ * ‖referenceDensityHeatGaussian s q‖) := by
  let A : ℝ := max 1 (2 / s)
  let t (q : ReferenceDensityGreenPlane) : ℝ := s / 2 * ‖q‖ ^ 2
  have hsC : 0 < ((s / 2 : ℝ) : ℂ).re := by simp [hs]
  have hgaussC : Integrable (fun q : ReferenceDensityGreenPlane =>
      Complex.exp (-((s / 2 : ℝ) : ℂ) * (‖q‖ : ℝ) ^ 2)) := by
    convert (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ReferenceDensityGreenPlane) hsC 0 (0 : ReferenceDensityGreenPlane)) using 1
    funext q
    congr 1
    ring_nf
  have hnorm (a : ℝ) (q : ReferenceDensityGreenPlane) :
      ‖Complex.exp (-(a : ℂ) * (‖q‖ : ℝ) ^ 2)‖ =
        Real.exp (-a * ‖q‖ ^ 2) := by
    simpa [Complex.ofReal_re, Complex.ofReal_im] using
      (GaussianFourier.norm_cexp_neg_mul_sq_add_mul_I (a : ℂ) 0 ‖q‖)
  have hdom : Integrable (fun q : ReferenceDensityGreenPlane =>
      A * ‖Complex.exp (-((s / 2 : ℝ) : ℂ) * (‖q‖ : ℝ) ^ 2)‖) :=
    hgaussC.norm.const_mul A
  refine hdom.mono' ?_ ?_
  · have hgcont : Continuous (referenceDensityHeatGaussian s) := by
      unfold referenceDensityHeatGaussian
      fun_prop
    exact (continuous_norm.mul (continuous_norm.comp hgcont)).aestronglyMeasurable
  · filter_upwards with q
    have hr : 0 ≤ ‖q‖ := norm_nonneg q
    have ht : 0 ≤ t q := by positivity [t]
    have htexp : 1 + t q ≤ Real.exp (t q) := by
      nlinarith [Real.add_one_le_exp (t q)]
    have hA0 : 1 ≤ A := le_max_left _ _
    have hA1 : 2 / s ≤ A := le_max_right _ _
    have hAcoef : 1 ≤ A * (s / 2) := by
      calc
        1 = (2 / s) * (s / 2) := by field_simp
        _ ≤ A * (s / 2) := mul_le_mul_of_nonneg_right hA1 (by positivity)
    have hrquadratic : ‖q‖ ≤ 1 + ‖q‖ ^ 2 := by nlinarith [sq_nonneg (‖q‖ - 1 / 2)]
    have hrbound : ‖q‖ ≤ A * Real.exp (t q) := by
      calc
        ‖q‖ ≤ 1 + ‖q‖ ^ 2 := hrquadratic
        _ ≤ A * (1 + t q) := by dsimp [t]; nlinarith
        _ ≤ A * Real.exp (t q) := by
          exact mul_le_mul_of_nonneg_left htexp (by dsimp [A]; positivity)
    have hexp : -s * ‖q‖ ^ 2 = -2 * t q := by dsimp [t]; ring
    have hhalf : -(s / 2) * ‖q‖ ^ 2 = -t q := by dsimp [t]; ring
    have hscalar : ‖q‖ * Real.exp (-s * ‖q‖ ^ 2) ≤
        A * Real.exp (-(s / 2) * ‖q‖ ^ 2) := by
      rw [hexp, hhalf]
      calc
        ‖q‖ * Real.exp (-2 * t q) ≤
            (A * Real.exp (t q)) * Real.exp (-2 * t q) :=
          mul_le_mul_of_nonneg_right hrbound (Real.exp_nonneg _)
        _ = A * Real.exp (-t q) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    calc
      ‖‖q‖ * ‖referenceDensityHeatGaussian s q‖‖ =
          ‖q‖ * Real.exp (-s * ‖q‖ ^ 2) := by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (norm_nonneg _)),
              referenceDensityHeatGaussian, hnorm s q]
      _ ≤ A * Real.exp (-(s / 2) * ‖q‖ ^ 2) := hscalar
      _ = A * ‖Complex.exp (-((s / 2 : ℝ) : ℂ) * (‖q‖ : ℝ) ^ 2)‖ := by
            rw [hnorm (s / 2) q]

/-- The heat-Gaussian derivative is integrable, by the first radial moment bound and the norm
bound for the rank-one inner-product map. -/
theorem referenceDensityHeatGaussian_fderiv_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fderiv ℝ (referenceDensityHeatGaussian s)) := by
  have hmoment := referenceDensityHeatGaussian_firstMoment_integrable s hs
  have hdom : Integrable (fun q : ReferenceDensityGreenPlane =>
      (2 * s) * (‖q‖ * ‖referenceDensityHeatGaussian s q‖)) := hmoment.const_mul (2 * s)
  refine hdom.mono' ?_ ?_
  · have hgcont : Continuous (referenceDensityHeatGaussian s) := by
      unfold referenceDensityHeatGaussian
      fun_prop
    have hcont : Continuous (fderiv ℝ (referenceDensityHeatGaussian s)) := by
      rw [show fderiv ℝ (referenceDensityHeatGaussian s) =
        fun q => (-2 * (s : ℂ) * referenceDensityHeatGaussian s q) •
          (Complex.ofRealCLM.comp (innerSL ℝ q)) by
            funext q
            exact referenceDensityHeatGaussian_fderiv s q]
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with q
    have hcomp : ‖Complex.ofRealCLM.comp (innerSL ℝ q)‖ ≤ ‖q‖ := by
      calc
        ‖Complex.ofRealCLM.comp (innerSL ℝ q)‖ ≤
            ‖Complex.ofRealCLM‖ * ‖innerSL ℝ q‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖q‖ := by simp [innerSL_apply_norm]
    rw [referenceDensityHeatGaussian_fderiv]
    have hscoef : ‖-2 * (s : ℂ) * referenceDensityHeatGaussian s q‖ =
        (2 * s) * ‖referenceDensityHeatGaussian s q‖ := by
      rw [norm_mul, norm_mul]
      simp [Complex.norm_real, abs_of_nonneg hs.le]
    calc
      ‖(-2 * (s : ℂ) * referenceDensityHeatGaussian s q) •
          (Complex.ofRealCLM.comp (innerSL ℝ q))‖ =
          ‖-2 * (s : ℂ) * referenceDensityHeatGaussian s q‖ *
            ‖Complex.ofRealCLM.comp (innerSL ℝ q)‖ := norm_smul _ _
      _ ≤ ((2 * s) * ‖referenceDensityHeatGaussian s q‖) * ‖q‖ :=
          by rw [hscoef]; exact mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (2 * s) * (‖q‖ * ‖referenceDensityHeatGaussian s q‖) := by
          ring

/-- The Fourier transform of the derivative of a two-dimensional heat Gaussian. The spatial
frequency uses Mathlib's `2π` convention, while the shell kernel uses the rescaled frequency. The
integrability premise is the standard first-moment Gaussian condition required by the derivative
of the Fourier integral. -/
theorem referenceDensityHeatGaussian_fderiv_fourier (s : ℝ) (hs : 0 < s)
    (w v : ReferenceDensityGreenPlane) :
    (𝓕 (fderiv ℝ (referenceDensityHeatGaussian s)) w) v =
      (2 * Real.pi * Complex.I) * ((⟪v, w⟫_ℝ : ℝ) : ℂ) *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖w‖ : ℝ) ^ 2 / (s : ℂ))) := by
  have hbase : Integrable (referenceDensityHeatGaussian s) := by
    have hsC : 0 < (s : ℂ).re := by simp [hs]
    convert (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ReferenceDensityGreenPlane) hsC 0 (0 : ReferenceDensityGreenPlane)) using 1
    funext q
    simp only [referenceDensityHeatGaussian, Complex.ofReal_pow]
    congr 1
    ring_nf
  have hdiff : Differentiable ℝ (referenceDensityHeatGaussian s) :=
    fun q => (referenceDensityHeatGaussian_hasFDerivAt s q).differentiableAt
  have hderiv := referenceDensityHeatGaussian_fderiv_integrable s hs
  have hft := Real.fourier_fderiv (f := referenceDensityHeatGaussian s) hbase hdiff hderiv
  have happly := congrArg (fun A : ReferenceDensityGreenPlane →L[ℝ] ℂ => A v)
    (congrFun hft w)
  calc
    _ = -(2 * Real.pi * Complex.I) • ((-innerSL ℝ w) v) •
        (𝓕 (referenceDensityHeatGaussian s) w) := happly
    _ = (2 * Real.pi * Complex.I) * ((⟪v, w⟫_ℝ : ℝ) : ℂ) *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖w‖ : ℝ) ^ 2 / (s : ℂ))) := by
      have hG : referenceDensityHeatGaussian s = fun q : ReferenceDensityGreenPlane =>
          Complex.exp (-(s : ℂ) * (‖q‖ : ℝ) ^ 2) := by
        rfl
      rw [hG, fourier_gaussian_innerProductSpace (V := ReferenceDensityGreenPlane)
        (b := (s : ℂ)) (by simp [hs]) w]
      simp [innerSL_apply_apply, real_inner_comm, smul_eq_mul]
      ring

/-- Pairing a Schwartz test's Fourier transform against a heat Gaussian exchanges the Fourier
transform by Fubini. This is the fixed-heat-time Gaussian pairing used before integrating in `s`.
The expression uses Mathlib's `2π` Fourier convention. -/
theorem referenceDensityHeatGaussian_schwartzPairing (s : ℝ) (hs : 0 < s)
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    (∫ k : ReferenceDensityGreenPlane,
      (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ReferenceDensityGreenPlane) ψ k) *
        referenceDensityHeatGaussian s k) =
      ∫ y : ReferenceDensityGreenPlane, ψ y *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖y‖ : ℝ) ^ 2 / (s : ℂ))) := by
  have hgauss : Integrable (referenceDensityHeatGaussian s) := by
    have hsC : 0 < (s : ℂ).re := by simp [hs]
    convert (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ReferenceDensityGreenPlane) hsC 0 (0 : ReferenceDensityGreenPlane)) using 1
    funext q
    simp only [referenceDensityHeatGaussian, Complex.ofReal_pow]
    congr 1
    ring_nf
  have hflip : (innerₗ ReferenceDensityGreenPlane).flip =
      innerₗ ReferenceDensityGreenPlane := by
    ext x y
    exact real_inner_comm x y
  have hpair := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := 𝐞) (μ := volume) (ν := volume)
    (L := innerₗ ReferenceDensityGreenPlane)
    (f := ψ) (g := referenceDensityHeatGaussian s)
    Real.continuous_fourierChar continuous_inner ψ.integrable hgauss
  calc
    _ = ∫ k : ReferenceDensityGreenPlane,
        VectorFourier.fourierIntegral 𝐞 volume (innerₗ ReferenceDensityGreenPlane) ψ k •
          referenceDensityHeatGaussian s k := by
          simp only [smul_eq_mul]
    _ = ∫ y : ReferenceDensityGreenPlane,
        ψ y • VectorFourier.fourierIntegral 𝐞 volume
          (innerₗ ReferenceDensityGreenPlane).flip (referenceDensityHeatGaussian s) y := hpair
    _ = ∫ y : ReferenceDensityGreenPlane, ψ y *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖y‖ : ℝ) ^ 2 / (s : ℂ))) := by
          apply integral_congr_ae
          filter_upwards with y
          rw [hflip]
          change ψ y * 𝓕 (referenceDensityHeatGaussian s) y = _
          rw [show referenceDensityHeatGaussian s =
            fun q : ReferenceDensityGreenPlane =>
              Complex.exp (-(s : ℂ) * (‖q‖ : ℝ) ^ 2) by rfl]
          rw [fourier_gaussian_innerProductSpace (V := ReferenceDensityGreenPlane)
            (b := (s : ℂ)) (by simp [hs]) y]

/-- The inverse Fourier transform of the unnormalized two-dimensional heat Gaussian. -/
theorem referenceDensityCauchy_heatGaussian_fourier (s : ℝ) (hs : 0 < s)
    (x : ReferenceDensityGreenPlane) :
    (∫ k : ReferenceDensityGreenPlane,
      Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2) *
        Complex.exp (-((⟪k, x⟫_ℝ : ℂ) * Complex.I))) =
      (Real.pi / s : ℂ) *
        Complex.exp (-((‖x‖ : ℝ) ^ 2 / (4 * s) : ℝ) : ℂ) := by
  let w : ReferenceDensityGreenPlane := ((2 * Real.pi)⁻¹) • x
  have hcoef : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hdim : Module.finrank ℝ ReferenceDensityGreenPlane = 2 := by
    simp [ReferenceDensityGreenPlane]
  have hnormw : ‖w‖ ^ 2 = ((2 * Real.pi)⁻¹) ^ 2 * ‖x‖ ^ 2 := by
    simp [w, norm_smul, abs_of_pos hcoef]
    ring
  have hfreq (k : ReferenceDensityGreenPlane) :
      Complex.exp ((↑(-2 * Real.pi * ⟪k, w⟫_ℝ) * Complex.I)) =
        Complex.exp (-((⟪k, x⟫_ℝ : ℂ) * Complex.I)) := by
    congr 1
    dsimp [w]
    rw [real_inner_smul_right]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hFourier := fourier_gaussian_innerProductSpace
    (V := ReferenceDensityGreenPlane) (b := (s : ℂ)) (by simp [hs]) w
  have hphase :
      (∫ k : ReferenceDensityGreenPlane,
        Complex.exp (-((⟪k, x⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2)) =
        𝓕 (fun k : ReferenceDensityGreenPlane =>
          Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2)) w := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with k
    rw [hfreq]
    simp only [smul_eq_mul]
  calc
    _ = ∫ k : ReferenceDensityGreenPlane,
        Complex.exp (-((⟪k, x⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2) := by
          apply integral_congr_ae
          filter_upwards with k
          ring
    _ = 𝓕 (fun k : ReferenceDensityGreenPlane =>
          Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2)) w := hphase
    _ = (Real.pi / s : ℂ) *
          Complex.exp (-((‖x‖ : ℝ) ^ 2 / (4 * s) : ℝ) : ℂ) := by
          rw [hFourier]
          rw [hdim]
          have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          have hnormwC : (‖w‖ : ℂ) ^ 2 =
              (((2 * Real.pi)⁻¹) ^ 2 * ‖x‖ ^ 2 : ℂ) := by
            exact_mod_cast hnormw
          have hnormexp :
              -((Real.pi : ℝ) ^ 2 : ℂ) * (‖w‖ : ℝ) ^ 2 / (s : ℂ) =
                -((‖x‖ : ℝ) ^ 2 / (4 * s) : ℝ) := by
            rw [hnormwC]
            push_cast
            field_simp [Real.pi_ne_zero, hs.ne']
            ring
          rw [hnormexp]
          simp [hsC]

/-- The inverse transform of the conjugate chiral symbol times a heat Gaussian, after integrating
over heat time, is `-i/(2π)` times the reciprocal chiral coordinate. The constant follows from the
repository's `(4π²)⁻¹` inverse-Fourier normalization. -/
noncomputable def referenceDensityCauchyHeatProfile (chirality : Bool) (x : ℝ × ℝ)
    (s : ℝ) : ℂ :=
  (((x.1 : ℂ) - Complex.I * (((if chirality then x.2 else -x.2 : ℝ) : ℂ))) /
      ((8 * Real.pi : ℝ) : ℂ)) *
    ((Real.exp (-((momentumNorm x) ^ 2 / (4 * s))) / s ^ 2 : ℝ) : ℂ)

/-- The heat-time integral evaluates to the explicitly normalized planar Cauchy kernel. -/
theorem referenceDensityCauchy_heatProfile_integral (chirality : Bool) (x : ℝ × ℝ)
    (hx : x ≠ (0, 0)) :
    (∫ s : ℝ in Set.Ioi 0, referenceDensityCauchyHeatProfile chirality x s) =
      (-Complex.I / (2 * Real.pi : ℝ)) *
        (referenceDensityShellDispersion chirality x)⁻¹ := by
  have hsum : 0 < x.1 ^ 2 + x.2 ^ 2 := by
    rcases ne_or_eq x.1 0 with h₁ | h₁
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h₁) (le_add_of_nonneg_right (sq_nonneg x.2))
    · have h₂ : x.2 ≠ 0 := by
        intro h₂
        exact hx (Prod.ext h₁ h₂)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero h₂) (le_add_of_nonneg_left (sq_nonneg x.1))
  have hr : 0 < momentumNorm x := by
    dsimp [momentumNorm]
    exact Real.sqrt_pos.2 hsum
  have hr_sqR : momentumNorm x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    dsimp [momentumNorm]
    rw [Real.sq_sqrt (by positivity)]
  have hr_sq : ((momentumNorm x) ^ 2 : ℂ) =
      ((x.1 ^ 2 + x.2 ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr_sqR
  have hDnorm := referenceDensityShellDispersion_norm chirality x
  have hD : referenceDensityShellDispersion chirality x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDnorm
    exact hr.ne' hDnorm.symm
  have hDprod : referenceDensityShellDispersion chirality x *
      star (referenceDensityShellDispersion chirality x) =
        ((momentumNorm x : ℝ) ^ 2 : ℂ) := by
    calc
      _ = star (referenceDensityShellDispersion chirality x) *
          referenceDensityShellDispersion chirality x := by ring
      _ = (Complex.normSq (referenceDensityShellDispersion chirality x) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]
        simp [Complex.star_def, mul_comm]
      _ = ((‖referenceDensityShellDispersion chirality x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_norm_sq]
      _ = _ := by rw [hDnorm]; norm_cast
  have hnum : (x.1 : ℂ) - Complex.I * (((if chirality then x.2 else -x.2 : ℝ) : ℂ)) =
      -Complex.I * star (referenceDensityShellDispersion chirality x) := by
    cases chirality <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I] <;> ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring
  have hDprodC : referenceDensityShellDispersion chirality x *
      star (referenceDensityShellDispersion chirality x) =
        (momentumNorm x : ℂ) ^ 2 := by
    simpa [Complex.ofReal_pow] using hDprod
  have hDinv : (referenceDensityShellDispersion chirality x)⁻¹ =
      star (referenceDensityShellDispersion chirality x) /
        (momentumNorm x : ℂ) ^ 2 := by
    rw [← hDprodC]
    have hstarD : star (referenceDensityShellDispersion chirality x) ≠ 0 := star_ne_zero.mpr hD
    field_simp [hD, hstarD]
  have hheat := referenceDensityCauchy_heatTime_integral (momentumNorm x) hr
  have hintegral :
      (∫ s : ℝ in Set.Ioi 0,
        Real.exp (-((momentumNorm x) ^ 2 / (4 * s))) / s ^ 2) =
          4 / (momentumNorm x) ^ 2 := hheat
  have hheatcast : ((4 / (momentumNorm x) ^ 2 : ℝ) : ℂ) =
      (4 : ℂ) / (momentumNorm x : ℂ) ^ 2 := by
    push_cast
    ring
  have hcalc :
      (∫ s : ℝ in Set.Ioi 0, referenceDensityCauchyHeatProfile chirality x s) =
        ((((x.1 : ℂ) - Complex.I * (((if chirality then x.2 else -x.2 : ℝ) : ℂ))) /
          ((8 * Real.pi : ℝ) : ℂ)) *
          ((4 / (momentumNorm x) ^ 2 : ℝ) : ℂ)) := by
    unfold referenceDensityCauchyHeatProfile
    rw [integral_const_mul, integral_complex_ofReal, hintegral]
  rw [hcalc, hnum, hDinv, hheatcast]
  field_simp [Real.pi_ne_zero, hr.ne']
  norm_num
  ring

/-! ### Fixed-time Schwartz pairing

```lean
theorem referenceDensityHeatGaussian_schwartzPairing (s : ℝ) (hs : 0 < s)
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    (∫ k : ReferenceDensityGreenPlane,
      (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ReferenceDensityGreenPlane) ψ k) *
        referenceDensityHeatGaussian s k) =
      ∫ y : ReferenceDensityGreenPlane, ψ y *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖y‖ : ℝ) ^ 2 / (s : ℂ)))
```

- Test: `ψ` is a Schwartz function on the reference plane.
- Heat time: `hs` states the fixed time is positive.
- Pairing: the left side is the test Fourier transform paired with the heat Gaussian.
- Conclusion: Mathlib's Fubini pairing identity exchanges the transform, and the Gaussian
  transform gives the explicit physical-space factor.
 -/

/-! ### Derivative Fourier transform

```lean
theorem referenceDensityHeatGaussian_fderiv_fourier (s : ℝ) (hs : 0 < s)
    (w v : ReferenceDensityGreenPlane) :
    (𝓕 (fderiv ℝ (referenceDensityHeatGaussian s)) w) v =
      (2 * Real.pi * Complex.I) * ((⟪v, w⟫_ℝ : ℝ) : ℂ) *
        ((Real.pi / (s : ℂ)) ^
          (Module.finrank ℝ ReferenceDensityGreenPlane / 2 : ℂ) *
          Complex.exp (-((Real.pi : ℝ) ^ 2 : ℂ) * (‖w‖ : ℝ) ^ 2 / (s : ℂ)))
```

- Heat time: `s > 0` is the scalar parameter.
- Frequencies: `w` is the Fourier frequency and `v` selects a derivative component.
- Integrability: the first radial moment estimate and the rank-one derivative formula establish
  the derivative integrability required by Mathlib's Fourier derivative theorem.
- Conclusion: differentiating the Gaussian Fourier transform inserts the frequency component
  with the `2π i` factor in Mathlib's convention.
 -/

/-! ### Gaussian first moment

```lean
theorem referenceDensityHeatGaussian_firstMoment_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ReferenceDensityGreenPlane =>
      ‖q‖ * ‖referenceDensityHeatGaussian s q‖)
```

- Heat time: `hs` states the parameter is positive.
- Conclusion: the first radial moment is integrable by comparison with a Gaussian of half the
  decay rate.
 -/

/-! ### Derivative integrability

```lean
theorem referenceDensityHeatGaussian_fderiv_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fderiv ℝ (referenceDensityHeatGaussian s))
```

- Heat time: `hs` states the parameter is positive.
- Conclusion: the explicit rank-one derivative is integrable using the first moment bound.
 -/

/-! ### Scalar heat Gaussian transform

```lean
theorem referenceDensityCauchy_heatGaussian_fourier (s : ℝ) (hs : 0 < s)
    (x : ReferenceDensityGreenPlane) :
    (∫ k : ReferenceDensityGreenPlane,
      Complex.exp (-(s : ℂ) * (‖k‖ : ℝ) ^ 2) *
        Complex.exp (-((⟪k, x⟫_ℝ : ℂ) * Complex.I))) =
      (Real.pi / s : ℂ) *
        Complex.exp (-((‖x‖ : ℝ) ^ 2 / (4 * s) : ℝ) : ℂ)
```

- Heat time: `s > 0` is the scalar heat parameter.
- Spatial point: `x` is any point of the physical plane.
- Phase convention: the Fourier phase is `exp(-i ⟪k,x⟫)`.
- Conclusion: the unnormalized heat Gaussian transforms to `(π/s) exp(-|x|²/(4s))` in two
  dimensions.
 -/

/-! ### Heat-time Cauchy kernel

```lean
theorem referenceDensityCauchy_heatProfile_integral (chirality : Bool) (x : ℝ × ℝ)
    (hx : x ≠ (0, 0)) :
    (∫ s : ℝ in Set.Ioi 0, referenceDensityCauchyHeatProfile chirality x s) =
      (-Complex.I / (2 * Real.pi : ℝ)) *
        (referenceDensityShellDispersion chirality x)⁻¹
```

- Chirality and spatial point: `chirality` selects the chiral component and `x` is a noncollision
  point by `hx`.
- Heat profile: `referenceDensityCauchyHeatProfile` is the explicit first-derivative Gaussian
  with the `(4π²)⁻¹` inverse-transform normalization.
- Conclusion: its heat-time integral is `-i/(2π)` times the reciprocal adapted dispersion.
 -/

end TiltedIsing.Impl.RG
