-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthHessianBound
import Mathlib.Tactic

/-! # Weighted variation of the fixed-width torus potential -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The width-scaled potential on the physical square torus. -/
@[expose] noncomputable def referencePlanar_widthTorusPotential (T w : ℝ)
    (hT : 0 < T) (hw : 0 < w) : ReferenceUVSquareTorus (w * T) → ℂ :=
  fun z => ((w ^ 2)⁻¹ : ℂ) * referenceUV_gaussianTorusPotential T
    (referencePlanar_widthTorusBack T w hT hw z)

/-- The weighted variation is bounded uniformly in the torus side, for fixed width. -/
theorem referencePlanar_widthTorusPotential_variation (w κ : ℝ)
    (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)]
      (hT : 0 < T), 1 ≤ T →
      (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * T) κ z ∂
        (volume.withDensityᵥ (referencePlanar_widthTorusPotential T w hT hw)).variation) ≤
          ENNReal.ofReal B := by
  obtain ⟨vInf, v₁, v₂, _, hv₁, _, hv⟩ :=
    referenceUV_gaussianTorusPotential_bounds (κ * Real.sqrt w)
      (mul_nonneg hκ (Real.sqrt_nonneg _))
  let a : ℝ := (w ^ 2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a * ((max 1 w)^2 * (w^2 * v₁)), by positivity, ?_⟩
  intro T hTinst hwT hT hside
  let v := referenceUV_gaussianTorusPotential T
  let u := referencePlanar_widthTorusPotential T w hT hw
  have H := hv T hside
  have hu : Continuous u := continuous_const.mul
    (H.continuous.comp (referencePlanar_widthTorusBack_continuous T w hT hw))
  have hi : Integrable u volume := hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvint : Integrable v volume := H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Measurable (fun z => ‖v z‖ₑ) := H.continuous.measurable.enorm
  have hm₁ : (∫⁻ z, referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt w) z * ‖v z‖ₑ) ≤ ENNReal.ofReal v₁ := by
    have h := H.variation
    rw [Measure.variation_withDensityᵥ hvint, lintegral_withDensity_eq_lintegral_mul₀
      hm.aemeasurable (referenceUV_torusScalarEdgeWeight_measurable T _).aemeasurable] at h
    simp only [Pi.mul_apply] at h
    simpa only [mul_comm] using h
  rw [Measure.variation_withDensityᵥ hi, lintegral_withDensity_eq_lintegral_mul₀
    hu.measurable.enorm.aemeasurable
    (referenceUV_torusScalarEdgeWeight_measurable (w * T) κ).aemeasurable]
  have hb := referencePlanar_widthTorus_scaled_majorant_mass T w κ v₁ a hT hw hκ hv₁ ha
    (fun z => ‖v z‖ₑ) hm hm₁
  apply le_trans _ hb
  apply lintegral_mono
  intro z
  dsimp [u, referencePlanar_widthTorusPotential, a]
  rw [enorm_mul, ← ofReal_norm, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, ← inv_pow]
  dsimp [v]
  simp only [mul_comm, mul_assoc]
  exact le_rfl

end TiltedIsing.Impl.RG
