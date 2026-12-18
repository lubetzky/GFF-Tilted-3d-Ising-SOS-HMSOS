-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNorm
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-!
# Spectral low functions, including plane waves

§5.4.1 [`sec:infrared-scales`]. We identify the real momentum plane
with ℂ. A finite complex spectral measure is represented by an integrable
complex density against a finite positive measure. This includes atomic
spectral measures and hence plane waves. The field label supplies the
opposite black/white Fourier signs. No pin or cutoff projection is part
of a low function.
-/

public section
open Classical MeasureTheory
open scoped BigOperators FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

/-- Black and white use opposite quasi-particle Fourier phases. -/
@[expose] def jetLabelSign (α : Fin 4) : ℝ := if α.val % 2 = 0 then 1 else -1

/-- Low functions with spectral support in the closed radius-R ball.
An adapted elliptical support can be recorded by a smaller support set
inside this ball; this carrier does not assume a spectral density exists
with respect to Lebesgue measure. -/
structure JetLowFunction (R : ℝ) (α : Fin 4) where
  spectralMeasure : Measure ℂ
  finite : IsFiniteMeasure spectralMeasure
  density : ℂ → ℂ
  density_integrable : Integrable density spectralMeasure
  support : ∀ᵐ q ∂spectralMeasure, ‖q‖ ≤ R

/-- The Fourier transform with the manuscript's phase `exp(i σ q·x)`.
The real Fourier transform in Mathlib uses `exp(-2π i q·x)`. -/
@[expose] noncomputable def JetLowFunction.value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℂ) : ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar φ.spectralMeasure
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).toLinearMap₁₂ φ.density
    ((-jetLabelSign α / (2 * Real.pi)) • x)

/-- The cycles-per-unit Fourier normalization converts exactly to the
manuscript's signed angular-momentum phase. -/
theorem JetLowFunction.value_eq_integral_phase {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℂ) :
    φ.value x = ∫ q, Complex.exp (Complex.I *
      ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) * φ.density q ∂φ.spectralMeasure := by
  unfold value VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards with q
  change (Real.fourierChar (-inner ℝ q ((-jetLabelSign α / (2 * Real.pi)) • x)) : ℂ) *
    φ.density q = _
  rw [Real.fourierChar_apply, real_inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- Every spectral moment is integrable, proved from bounded support. -/
theorem JetLowFunction.moment_integrable {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (n : ℕ) :
    Integrable (fun q : ℂ => ‖q‖ ^ n * ‖φ.density q‖) φ.spectralMeasure := by
  refine (φ.density_integrable.norm.const_mul (R ^ n)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul
      φ.density_integrable.norm.aestronglyMeasurable) ?_
  filter_upwards [φ.support] with q hq
  simpa only [norm_mul, norm_pow, norm_norm] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg q) hq n)
      (norm_nonneg (φ.density q))

/-- Smooth means `ContDiff ℝ ∞`, rather than analytic `ContDiff ℝ ⊤`.
Bounded spectral support supplies all derivatives without a new premise. -/
theorem JetLowFunction.contDiff {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) :
    ContDiff ℝ ∞ φ.value := by
  have hf : ContDiff ℝ ∞ (VectorFourier.fourierIntegral Real.fourierChar φ.spectralMeasure
      (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).toLinearMap₁₂ φ.density) :=
    VectorFourier.contDiff_fourierIntegral (innerSL ℝ) (fun n _ => φ.moment_integrable n)
  have hg : ContDiff ℝ ∞ (fun x : ℂ => (-jetLabelSign α / (2 * Real.pi)) • x) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ => (-jetLabelSign α / (2 * Real.pi) : ℝ))).smul
      (contDiff_id : ContDiff ℝ ∞ (fun x : ℂ => x))
  unfold JetLowFunction.value
  exact hf.comp hg

/-- A low function is bounded uniformly over the position plane. -/
theorem JetLowFunction.norm_value_le {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℂ) :
    ‖φ.value x‖ ≤ ∫ q, ‖φ.density q‖ ∂φ.spectralMeasure :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- A plane wave is a genuine element of the carrier, with atomic spectral
measure. It is not excluded by a Lebesgue-density requirement. -/
@[expose] noncomputable def JetLowFunction.planeWave (R : ℝ) (α : Fin 4)
    (q : ℂ) (hq : ‖q‖ ≤ R) : JetLowFunction R α where
  spectralMeasure := Measure.dirac q
  finite := by infer_instance
  density _ := 1
  density_integrable := integrable_const _
  support := by simpa using hq

/-- The plane-wave representative has the advertised Fourier character. -/
theorem JetLowFunction.planeWave_value (R : ℝ) (α : Fin 4) (q : ℂ)
    (hq : ‖q‖ ≤ R) (x : ℂ) :
    (planeWave R α q hq).value x =
      (Real.fourierChar (-inner ℝ q ((-jetLabelSign α / (2 * Real.pi)) • x)) : ℂ) := by
  simp [value, planeWave, VectorFourier.fourierIntegral, Circle.smul_def]

end TiltedIsing.Impl.RG
