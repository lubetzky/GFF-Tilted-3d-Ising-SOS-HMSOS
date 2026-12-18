-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-! # Interchange of a scalar integral with a complex-measure integral

Step (b3) of the plane readout, piece 1.  A finite complex measure `μ` is the density
`ComplexMeasure.rnDeriv μ |μ|` against its variation.  Hence the integral against `μ` of a function
that is itself a Bochner integral over an auxiliary space commutes with that Bochner integral, as
soon as the joint integrand is integrable against `|μ|` times the auxiliary measure. -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A finite complex measure is its Radon-Nikodym density against its variation. -/
theorem complex_withDensityᵥ_rnDeriv_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    μ.variation.withDensityᵥ (ComplexMeasure.rnDeriv μ μ.variation) = μ := by
  have hvanish {E : Set X} (hzero : μ.variation.toENNRealVectorMeasure E = 0) :
      μ E = 0 := by
    by_cases hE : MeasurableSet E
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hzero
      exact (VectorMeasure.variation_apply_eq_zero hE).mp hzero E (fun _ hx => hx) hE
    · exact μ.not_measurable hE
  have hre : ComplexMeasure.re μ ≪ᵥ μ.variation.toENNRealVectorMeasure := by
    intro E hE
    change (μ E).re = 0
    simp [hvanish hE]
  have him : ComplexMeasure.im μ ≪ᵥ μ.variation.toENNRealVectorMeasure := by
    intro E hE
    change (μ E).im = 0
    simp [hvanish hE]
  have h := ComplexMeasure.integrable_rnDeriv μ μ.variation
  ext E hE : 1
  rw [withDensityᵥ_apply h hE]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re h.integrableOn, RCLike.re_eq_complex_re]
    change (∫ x in E, (ComplexMeasure.re μ).rnDeriv μ.variation x ∂μ.variation) = (μ E).re
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hre]
    rfl
  · rw [← RCLike.im_eq_complex_im, ← integral_im h.integrableOn, RCLike.im_eq_complex_im]
    change (∫ x in E, (ComplexMeasure.im μ).rnDeriv μ.variation x ∂μ.variation) = (μ E).im
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ him]
    rfl

/-- The integral of an integrable function against a finite complex measure is the integral of the
function times the Radon-Nikodym density against the variation. -/
theorem vectorIntegral_eq_integral_rnDeriv {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (T : X → ℂ) (hT : Measurable T)
    (hi : μ.Integrable T) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ x, T x * ComplexMeasure.rnDeriv μ μ.variation x ∂μ.variation := by
  have hD := ComplexMeasure.integrable_rnDeriv μ μ.variation
  have hη := complex_withDensityᵥ_rnDeriv_variation μ
  have hnorm : (fun x => ‖ComplexMeasure.rnDeriv μ μ.variation x‖ₑ) =ᵐ[μ.variation]
      fun _ => 1 := by
    have he := Measure.variation_withDensityᵥ hD
    rw [hη] at he
    apply (withDensity_eq_iff_of_sigmaFinite hD.aestronglyMeasurable.enorm
      aemeasurable_const).mp
    simpa using he.symm
  have hTD : Integrable (fun x => T x * ComplexMeasure.rnDeriv μ μ.variation x) μ.variation := by
    refine hi.norm.mono' (hT.aestronglyMeasurable.mul hD.1) ?_
    filter_upwards [hnorm] with x hx
    have : ‖ComplexMeasure.rnDeriv μ μ.variation x‖ = 1 := by
      have := congrArg ENNReal.toReal hx
      simpa using this
    simp [this]
  have hi' : (μ.variation.withDensityᵥ (ComplexMeasure.rnDeriv μ μ.variation)).Integrable T := by
    rw [hη]; exact hi
  have h := referenceUV_pair_withDensityᵥ_of_integrable μ.variation
    (ComplexMeasure.rnDeriv μ μ.variation) hD T hT hi' hTD
  rw [hη] at h
  exact h

/-- A complex constant factors out of the integral against a finite complex measure. -/
theorem vectorIntegral_const_mul {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (c : ℂ) (f : X → ℂ)
    (hf : Measurable f) (hi : μ.Integrable f) :
    (∫ᵛ x, c * f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      c * ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [vectorIntegral_eq_integral_rnDeriv μ (fun x => c * f x) (measurable_const.mul hf)
    (hi.const_mul c), vectorIntegral_eq_integral_rnDeriv μ f hf hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- Interchange of the Bochner integral over an auxiliary space with the integral against a finite
complex measure. -/
theorem vectorIntegral_integral_comm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (ν : Measure Y) [SigmaFinite ν]
    (g : X → Y → ℂ) (hgm : Measurable (Function.uncurry g))
    (hg : Integrable (Function.uncurry g) (μ.variation.prod ν)) :
    (∫ᵛ x, (∫ y, g x y ∂ν) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ y, (∫ᵛ x, g x y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) ∂ν := by
  set a := ComplexMeasure.rnDeriv μ μ.variation with ha_def
  have hD := ComplexMeasure.integrable_rnDeriv μ μ.variation
  have haM : Measurable a := by
    apply measurable_of_re_im
    · exact SignedMeasure.measurable_rnDeriv _ _
    · exact SignedMeasure.measurable_rnDeriv _ _
  have hη := complex_withDensityᵥ_rnDeriv_variation μ
  have hnorm : (fun x => ‖a x‖ₑ) =ᵐ[μ.variation] fun _ => 1 := by
    have he := Measure.variation_withDensityᵥ hD
    rw [hη] at he
    apply (withDensity_eq_iff_of_sigmaFinite hD.aestronglyMeasurable.enorm
      aemeasurable_const).mp
    simpa using he.symm
  have hnorm1 : ∀ᵐ x ∂μ.variation, ‖a x‖ = 1 := by
    filter_upwards [hnorm] with x hx
    have := congrArg ENNReal.toReal hx
    simpa using this
  -- the integrand against the density is integrable on the product
  have hG : Integrable (fun p : X × Y => g p.1 p.2 * a p.1) (μ.variation.prod ν) := by
    have hnormP : ∀ᵐ p ∂(μ.variation.prod ν), ‖a p.1‖ = 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ.variation) (ν := ν)).ae hnorm1
    refine hg.norm.mono' (hgm.mul (haM.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [hnormP] with p hp
    simp [hp, Function.uncurry]
  -- the inner integral over `y` is integrable against the variation
  have hinner : Integrable (fun x => ∫ y, g x y ∂ν) μ.variation := by
    have := hg.integral_prod_left
    exact this
  have hinnerM : Measurable (fun x => ∫ y, g x y ∂ν) :=
    (hgm.stronglyMeasurable.integral_prod_right').measurable
  rw [vectorIntegral_eq_integral_rnDeriv μ _ hinnerM hinner]
  -- the right side: for almost every `y` the slice is integrable
  have hslice : ∀ᵐ y ∂ν, Integrable (fun x => g x y) μ.variation := hg.prod_left_ae
  have hRHS : ∀ᵐ y ∂ν, (∫ᵛ x, g x y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ x, g x y * a x ∂μ.variation := by
    filter_upwards [hslice] with y hy
    exact vectorIntegral_eq_integral_rnDeriv μ _ (hgm.comp (measurable_id.prodMk measurable_const))
      hy
  rw [integral_congr_ae hRHS]
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hG

end TiltedIsing.Impl.Reference.Packet7R1
