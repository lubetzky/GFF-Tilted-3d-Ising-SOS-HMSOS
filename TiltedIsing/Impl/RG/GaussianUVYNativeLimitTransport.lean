-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYDensityLimits
public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
import TiltedIsing.Impl.RG.GaussianUVYWeightComparison
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-! # Densities of the native variation limits -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Pointwise Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- A complex measure with absolutely continuous variation has a measurable
integrable representative against the original positive measure. -/
theorem packet8UV_exists_density_of_variation_ac
    {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    (μ : VectorMeasure X ℂ) (hμ : μ.variation ≪ m) :
    ∃ f : X → ℂ, Measurable f ∧ Integrable f m ∧ m.withDensityᵥ f = μ := by
  have hz (E : Set X) (hE : m.toENNRealVectorMeasure E = 0) : μ E = 0 := by
    by_cases hEm : MeasurableSet E
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hEm] at hE
      exact (VectorMeasure.variation_apply_eq_zero hEm).mp (hμ hE) E
        (fun _ hx => hx) hEm
    · exact μ.not_measurable hEm
  have hre : (ComplexMeasure.re μ) ≪ᵥ m.toENNRealVectorMeasure :=
    fun E hE => by change (μ E).re = 0; simp [hz E hE]
  have him : (ComplexMeasure.im μ) ≪ᵥ m.toENNRealVectorMeasure :=
    fun E hE => by change (μ E).im = 0; simp [hz E hE]
  let f := ComplexMeasure.rnDeriv μ m
  have hf : Measurable f := by
    unfold f ComplexMeasure.rnDeriv
    exact measurable_of_re_im (SignedMeasure.measurable_rnDeriv _ _)
      (SignedMeasure.measurable_rnDeriv _ _)
  have hi : Integrable f m := ComplexMeasure.integrable_rnDeriv μ m
  refine ⟨f, hf, hi, ?_⟩
  ext E hE : 1
  rw [withDensityᵥ_apply hi hE]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hi.integrableOn, RCLike.re_eq_complex_re]
    change (∫ x in E, (ComplexMeasure.re μ).rnDeriv m x ∂m) = (ComplexMeasure.re μ) E
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hre]
  · rw [← RCLike.im_eq_complex_im, ← integral_im hi.integrableOn, RCLike.im_eq_complex_im]
    change (∫ x in E, (ComplexMeasure.im μ).rnDeriv m x ∂m) = (ComplexMeasure.im μ) E
    rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ him]

/-- Restriction of a represented complex measure uses the same density. -/
theorem packet8UV_withDensity_restrict
    {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℂ}
    (hi : Integrable f m) {E : Set X} (hE : MeasurableSet E) :
    (m.withDensityᵥ f).restrict E = (m.restrict E).withDensityᵥ f := by
  ext U hU : 1
  rw [VectorMeasure.restrict_apply _ hE hU, withDensityᵥ_apply hi (hU.inter hE),
    withDensityᵥ_apply hi.integrableOn hU, Measure.restrict_restrict hU]

/-- The weighted difference is bounded by the variation of the native
difference on the centered cell. -/
theorem packet8UVPairNorm_sub_le_of_nativeDensity
    (D : AdaptedInfraredCutoffData) (L κ c : ℝ) (hc : 0 ≤ c)
    (hcap : c ≤ 2 * κ / Real.sqrt (Real.sqrt 2)) (A : ℂ)
    (Y Z f g : ℝ × ℝ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (μ ν : VectorMeasure (ℝ × ℝ) ℂ)
    (hDensity :
      let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (packet8UVTorusSize D L / 2))
      Integrable f m ∧ Integrable g m ∧ μ = m.withDensityᵥ f ∧ ν = m.withDensityᵥ g)
    (hY : let s := packet8UVLengthUnit D
      ∀ᵐ y ∂volume.restrict (Metric.closedBall 0 (s*L/2)),
        Y ((-s⁻¹) • y) = A * (s : ℂ)^2 * f y)
    (hZ : let s := packet8UVLengthUnit D
      ∀ᵐ y ∂volume.restrict (Metric.closedBall 0 (s*L/2)),
        Z ((-s⁻¹) • y) = A * (s : ℂ)^2 * g y) :
    packet8UVPairNorm D c L (fun z => Y z - Z z) ≤ (2 * ‖A‖ₑ) *
      ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖) ∂(μ - ν).variation := by
  obtain ⟨hfi, hgi, hμ, hν⟩ := hDensity
  have h := packet8UVPairNorm_le_of_nativeCellVariation D L κ c hc hcap
    (fun z => Y z - Z z) (fun y => f y - g y) (hf.sub hg) A (hfi.sub hgi) (by
      dsimp only at hY hZ ⊢
      filter_upwards [hY, hZ] with y hy hz
      rw [hy, hz, mul_sub])
  rwa [withDensityᵥ_sub' hfi hgi, ← hμ, ← hν] at h

