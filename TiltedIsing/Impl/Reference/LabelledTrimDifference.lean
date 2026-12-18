-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import Mathlib.Tactic

/-! # Signed changes of Taylor segment measures -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- With the same pin and interpolation for both inputs, the
difference of the two signed Taylor coefficients is the Taylor
coefficient of the signed input difference. -/
theorem nativeLabelledTaylorJetMeasure_sub
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ ν : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (hμ : Integrable m μ.variation) (hν : Integrable m ν.variation) :
    referencePlanar_p115_taylorJetMeasure k (μ-ν) u m =
      referencePlanar_p115_taylorJetMeasure k μ u m -
      referencePlanar_p115_taylorJetMeasure k ν u m := by
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ρ := interval.withDensityᵥ (fun _ => (1 : ℂ))
  let d (p : X × ℝ) := (↑((1-p.2)^k * m p.1) : ℂ)
  let T (p : X × ℝ) := p.2 • u p.1
  have hρ : ρ.variation = interval := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  have finiteρ : IsFiniteMeasure ρ.variation := hρ ▸ inferInstanceAs (IsFiniteMeasure interval)
  have hT : Measurable T := measurable_snd.smul (hu.comp measurable_fst)
  have hd : Measurable d :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_const.sub measurable_snd).pow_const k).mul (hm.comp measurable_fst))
  have hInt (ξ : VectorMeasure X ℂ) [IsFiniteMeasure ξ.variation]
      (hξ : Integrable m ξ.variation) : (ξ.prod ρ B).Integrable d := by
    apply Integrable.prod_vectorMeasure
    rw [hρ]
    refine ((hξ.comp_fst interval).norm).mono' hd.aestronglyMeasurable ?_
    have ht : ∀ᵐ p : X × ℝ ∂ξ.variation.prod interval, p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with p hp
    change ‖(↑((1-p.2)^k * m p.1) : ℂ)‖ ≤ ‖m p.1‖
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
  have hIμ := hInt μ hμ
  have hIν := hInt ν hν
  have hp : (μ-ν).prod ρ B = μ.prod ρ B - ν.prod ρ B := complex_prod_sub_left μ ν ρ
  apply VectorMeasure.ext
  intro S hS
  change (((((μ-ν).prod ρ B).withDensity d B).map T) S) =
    (((μ.prod ρ B).withDensity d B).map T -
      ((ν.prod ρ B).withDensity d B).map T) S
  rw [hp, sub_apply, VectorMeasure.map_apply _ hT hS, VectorMeasure.map_apply _ hT hS,
    VectorMeasure.map_apply _ hT hS, VectorMeasure.withDensity_apply (hIμ.sub_vectorMeasure hIν),
    VectorMeasure.withDensity_apply hIμ, VectorMeasure.withDensity_apply hIν,
    VectorMeasure.restrict_sub, VectorMeasure.integral_sub_vectorMeasure hIμ.restrict hIν.restrict]

/-- A displacement moment on the common pin bounds the signed
difference after Taylor transport. The outgoing spatial weight can
therefore spend the reserve against the input difference itself. -/
theorem nativeLabelledTaylorJetMeasure_difference_mass_le
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ ν : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (hμ : Integrable m μ.variation) (hν : Integrable m ν.variation)
    (W : E → ℝ≥0∞) (hW : Measurable W)
    (hmono : ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, W (t • u x) ≤ W (u x)) :
    (∫⁻ y, W y ∂(referencePlanar_p115_taylorJetMeasure k μ u m -
        referencePlanar_p115_taylorJetMeasure k ν u m).variation) ≤
      ∫⁻ x, ‖m x‖ₑ * W (u x) ∂(μ-ν).variation := by
  have finite : IsFiniteMeasure (μ-ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  rw [← nativeLabelledTaylorJetMeasure_sub k μ ν u hu m hm hμ hν]
  exact referencePlanar_p115_taylorJetMeasure_weightedVariation_le k (μ-ν) u hu m hm W hW hmono

end TiltedIsing.Impl.Reference.Packet7R1
