-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContinuumBBF
import Mathlib.Tactic

/-! # Weighted bounds on the actual support of joined measures -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem complexProduct_variation_le
    {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (α : VectorMeasure A ℂ) (δ : VectorMeasure D ℂ)
    [IsFiniteMeasure α.variation] [IsFiniteMeasure δ.variation] :
    (α.prod δ (ContinuousLinearMap.mul ℝ ℂ)).variation ≤ α.variation.prod δ.variation := by
  simpa [ContinuousLinearMap.opENorm_mul] using
    (VectorMeasure.variation_prod_le (μ := α) (ν := δ) (B := ContinuousLinearMap.mul ℝ ℂ))

/-- The joining weight inequality is needed on the product of the
actual variations, which allows each incoming pin and any exact
support relation to be used before integration. -/
theorem referenceUV_joinCoefficients_weightedVariation_of_ae
    {X Y G Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) (m : Measure G)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : G → ℂ) (hC : Integrable C m) (restore : X × Y × G → Z)
    (hr : Measurable restore) (wx : X → ℝ≥0∞) (wy : Y → ℝ≥0∞)
    (wG : G → ℝ≥0∞) (w : Z → ℝ≥0∞)
    (hx : Measurable wx) (hy : Measurable wy) (hG : Measurable wG)
    (hw : Measurable w)
    (hweight : ∀ᵐ p ∂(μ.variation.prod (ν.variation.prod (m.withDensityᵥ C).variation)),
      w (restore p) ≤ wx p.1 * (wy p.2.1 * wG p.2.2)) :
    (∫⁻ z, w z ∂(referenceUV_joinCoefficients μ ν m C restore).variation) ≤
      (∫⁻ x, wx x ∂μ.variation) * (∫⁻ y, wy y ∂ν.variation) *
        (∫⁻ d, wG d * ‖C d‖ₑ ∂m) := by
  let ρ := m.withDensityᵥ C
  let B := ContinuousLinearMap.mul ℝ ℂ
  have : IsFiniteMeasure ρ.variation := by
    change IsFiniteMeasure (m.withDensityᵥ C).variation
    rw [Measure.variation_withDensityᵥ hC]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖C x‖ₑ ∂m) < ∞ from hC.2)⟩
  have hvar : (referenceUV_joinCoefficients μ ν m C restore).variation ≤
      (μ.variation.prod (ν.variation.prod ρ.variation)).map restore :=
    VectorMeasure.variation_map_le.trans (Measure.map_mono
      ((complexProduct_variation_le μ (ν.prod ρ B)).trans
        (Measure.prod_mono le_rfl (complexProduct_variation_le ν ρ))) hr)
  calc
    _ ≤ ∫⁻ z, w z ∂(μ.variation.prod (ν.variation.prod ρ.variation)).map restore :=
      lintegral_mono' hvar le_rfl
    _ = ∫⁻ p, w (restore p) ∂(μ.variation.prod (ν.variation.prod ρ.variation)) :=
      lintegral_map hw hr
    _ ≤ ∫⁻ p : X × Y × G, wx p.1 * (wy p.2.1 * wG p.2.2)
        ∂(μ.variation.prod (ν.variation.prod ρ.variation)) := lintegral_mono_ae hweight
    _ = _ := by
      have hinner : Measurable (fun p : Y × G => wy p.1 * wG p.2) := by fun_prop
      have houter : Measurable (fun p : X × Y × G => wx p.1 * (wy p.2.1 * wG p.2.2)) :=
        (hx.comp measurable_fst).mul (hinner.comp measurable_snd)
      rw [lintegral_prod _ houter.aemeasurable]
      simp_rw [lintegral_const_mul _ hinner, lintegral_mul_const _ hx,
        lintegral_prod _ hinner.aemeasurable, lintegral_const_mul _ hG, lintegral_mul_const _ hy]
      rw [show ρ.variation = m.withDensity (fun d => ‖C d‖ₑ) from
        Measure.variation_withDensityᵥ hC,
        lintegral_withDensity_eq_lintegral_mul₀ hC.aestronglyMeasurable.enorm
          hG.aemeasurable]
      have heq : (fun x => ‖C x‖ₑ) * wG = fun x => wG x * ‖C x‖ₑ :=
        funext fun x => mul_comm _ _
      rw [heq, mul_assoc]

end TiltedIsing.Impl.RG
