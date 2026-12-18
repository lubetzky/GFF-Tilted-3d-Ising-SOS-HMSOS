-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
import Mathlib.Tactic

/-! # Weighted variation of continuum Taylor coefficient measures -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Interpolation to the pin costs the displacement factor in variation.
A spatial weight that decreases along the interpolation segment may be
kept on the transported jet. -/
theorem referencePlanar_p115_taylorJetMeasure_weightedVariation_le
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (W : E → ℝ≥0∞) (hW : Measurable W)
    (hmono : ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, W (t • u x) ≤ W (u x)) :
    (∫⁻ y, W y ∂(referencePlanar_p115_taylorJetMeasure k μ u m).variation) ≤
      ∫⁻ x, ‖m x‖ₑ * W (u x) ∂μ.variation := by
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ρ := interval.withDensityᵥ (fun _ => (1 : ℂ))
  let ν := μ.prod ρ B
  let d := fun p : X × ℝ => (↑((1 - p.2)^k * m p.1) : ℂ)
  let T := fun p : X × ℝ => p.2 • u p.1
  let ξ := ν.withDensity d B
  have hρ : ρ.variation = interval := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  let _ : IsFiniteMeasure ρ.variation := hρ ▸ inferInstanceAs (IsFiniteMeasure interval)
  have hν : ν.variation ≤ μ.variation.prod interval := by
    simpa only [ν, B, hρ, ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := ρ) (B := B))
  have hξ : ξ.variation ≤ ν.variation.withDensity (fun x => ‖d x‖ₑ) := by
    have htrans : (ν.transpose B).variation = ν.variation :=
      VectorMeasure.variation_transpose_eq _ _ (fun a z => by simp [B, nnnorm_mul])
    simpa only [htrans] using (VectorMeasure.variation_WithDensity_le (μ := ν) (f := d) (B := B))
  have hT : Measurable T := measurable_snd.smul (hu.comp measurable_fst)
  have hd : Measurable d :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_const.sub measurable_snd).pow_const k).mul (hm.comp measurable_fst))
  have ht : ∀ᵐ p : X × ℝ ∂μ.variation.prod interval, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  change (∫⁻ y, W y ∂(ξ.map T).variation) ≤ _
  calc
    _ ≤ ∫⁻ y, W y ∂ξ.variation.map T :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ p, W (T p) ∂ξ.variation := lintegral_map hW hT
    _ ≤ ∫⁻ p, W (T p) ∂ν.variation.withDensity (fun p => ‖d p‖ₑ) :=
      lintegral_mono' hξ le_rfl
    _ = ∫⁻ p, ‖d p‖ₑ * W (T p) ∂ν.variation :=
      lintegral_withDensity_eq_lintegral_mul _ hd.enorm (hW.comp hT)
    _ ≤ ∫⁻ p, ‖d p‖ₑ * W (T p) ∂μ.variation.prod interval := lintegral_mono' hν le_rfl
    _ ≤ ∫⁻ p, (‖m p.1‖ₑ * W (u p.1)) * (1 : ℝ≥0∞) ∂μ.variation.prod interval := by
      apply lintegral_mono_ae
      filter_upwards [ht] with p hp
      rw [mul_one]
      apply mul_le_mul' _ (hmono _ _ hp)
      simp only [← ofReal_norm, d, Complex.norm_real, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])))
    _ = _ := by
      rw [lintegral_prod_mul (f := fun x => ‖m x‖ₑ * W (u x)) (g := fun _ : ℝ => 1)
        (hm.enorm.mul (hW.comp hu)).aemeasurable aemeasurable_const]
      simp [interval]

end TiltedIsing.Impl.RG
