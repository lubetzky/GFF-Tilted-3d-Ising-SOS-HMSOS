-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusComparison
import Mathlib.Tactic

/-! # Periodized Gaussian budgets on a positive width interval -/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.RG

/-- The potential budgets can be fixed on a whole compact interval of positive
widths. This includes the weighted Hessian mass used for the bubble difference. -/
theorem referencePlanar_widthTorusPotential_bounds_Icc (lo hi κ : ℝ)
    (hlo : 0 < lo) (hih : lo ≤ hi) (hκ : 0 ≤ κ) :
    ∃ vInf v₁ v₂ : ℝ, 0 ≤ vInf ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
      ∀ (w : ℝ) (hw : 0 < w), lo ≤ w → w ≤ hi →
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)] (hT : 0 < T), 1 ≤ T →
        ReferenceUVTorusPotentialBounds (w * T) κ vInf v₁ v₂
          (referencePlanar_widthTorusPotential T w hT hw) := by
  obtain ⟨uInf, u₁, u₂, hInf, h₁, h₂, hu⟩ :=
    referenceUV_gaussianTorusPotential_bounds (κ * Real.sqrt hi)
      (mul_nonneg hκ (Real.sqrt_nonneg _))
  let VInf : ℝ := lo⁻¹ ^ 2 * uInf
  let V₁ : ℝ := (max 1 hi)^2 * u₁
  let V₂ : ℝ := (max 1 hi)^2 * (lo⁻¹ ^ 2 * u₂)
  refine ⟨VInf, V₁, V₂, by dsimp [VInf]; positivity, by dsimp [V₁]; positivity,
    by dsimp [V₂]; positivity, ?_⟩
  intro w hw hlw hwh T _ _ ht hT₁
  have hv := hu T hT₁
  let back := referencePlanar_widthTorusBack T w ht hw
  have hback : Continuous back := referencePlanar_widthTorusBack_continuous T w ht hw
  have hwInv : w⁻¹ ≤ lo⁻¹ := (inv_le_inv₀ hw hlo).2 hlw
  have hmax : max 1 w ≤ max 1 hi := max_le_max le_rfl hwh
  have hweight (z : ReferenceUVSquareTorus T) :
      referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt w) z ≤
        referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt hi) z := by
    unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    gcongr
  obtain ⟨_, _, _, _, _, _, hwFixed⟩ := referencePlanar_widthTorusPotential_bounds w κ hw hκ
  refine ⟨continuous_const.mul (hv.continuous.comp hback), (hwFixed T ht hT₁).even, ?_, ?_, ?_⟩
  · intro z
    simp only [referencePlanar_widthTorusPotential, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← inv_pow]
    exact (mul_le_mul_of_nonneg_left (hv.supNorm (back z)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hw.le) hwInv 2) hInf)
  · let v := referenceUV_gaussianTorusPotential T
    let u := referencePlanar_widthTorusPotential T w ht hw
    have huC : Continuous u := continuous_const.mul (hv.continuous.comp hback)
    have hi : Integrable u volume := huC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hvint : Integrable v volume :=
      hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm : Measurable (fun z => ‖v z‖ₑ) := hv.continuous.measurable.enorm
    have hm₁ : (∫⁻ z, referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt w) z * ‖v z‖ₑ) ≤
        ENNReal.ofReal u₁ := by
      have h := hv.variation
      rw [Measure.variation_withDensityᵥ hvint, lintegral_withDensity_eq_lintegral_mul₀
        hm.aemeasurable (referenceUV_torusScalarEdgeWeight_measurable T _).aemeasurable] at h
      simp only [Pi.mul_apply] at h
      exact (lintegral_mono fun z => mul_le_mul' (hweight z) le_rfl).trans
        (by simpa only [mul_comm] using h)
    change (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * T) κ z ∂
      (volume.withDensityᵥ u).variation) ≤ _
    rw [Measure.variation_withDensityᵥ hi, lintegral_withDensity_eq_lintegral_mul₀
      huC.measurable.enorm.aemeasurable
      (referenceUV_torusScalarEdgeWeight_measurable (w * T) κ).aemeasurable]
    have hb := referencePlanar_widthTorus_scaled_majorant_mass T w κ u₁ (w ^ 2)⁻¹ ht hw hκ h₁
      (by positivity) (fun z => ‖v z‖ₑ) hm hm₁
    refine (lintegral_mono fun z => ?_).trans (hb.trans ?_)
    · dsimp [u, referencePlanar_widthTorusPotential, v]
      rw [enorm_mul, ← ofReal_norm, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hw]
      simp only [mul_comm, mul_assoc]
      exact le_rfl
    · apply ENNReal.ofReal_le_ofReal
      rw [show (w ^ 2)⁻¹ * ((max 1 w)^2 * (w ^ 2 * u₁)) = (max 1 w)^2 * u₁ by
        field_simp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax 2) h₁
  · rw [referencePlanar_widthTorusPotential_lift T w ht hw]
    obtain ⟨hC2, D, hDm, hD, hmass⟩ := hv.hessian
    have hmass' : (∫⁻ z, referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt w) z * D z) ≤
        ENNReal.ofReal u₂ :=
      (lintegral_mono fun z => mul_le_mul' (hweight z) le_rfl).trans hmass
    let a : ℝ := (w ^ 2)⁻¹ * w⁻¹ ^ 2
    have heq : w * T / w = T := by field_simp
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    let g := referenceUV_gaussianTorusPotential T ∘ referenceUV_toSquareTorus T
    have hfun : referencePlanar_widthPeriodicLift w (w * T) = ((w ^ 2)⁻¹ : ℂ) • (g ∘ A) := by
      funext x
      simp [referencePlanar_widthPeriodicLift, g, A, hw.ne']
      exact congrArg (fun t : ℝ => referenceUV_gaussianTorusPotential t
        (referenceUV_toSquareTorus t (w⁻¹ • x))) heq
    have hgA : ContDiff ℝ 2 (g ∘ A) := hC2.comp A.contDiff
    have hA : ‖A‖ ≤ w⁻¹ := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
      exact mul_le_of_le_one_right (inv_pos.mpr hw).le ContinuousLinearMap.norm_id_le
    have hconverted : ContDiff ℝ 2 (referencePlanar_widthPeriodicLift w (w * T)) ∧
        ∃ D : ReferenceUVSquareTorus T → ℝ≥0∞, Measurable D ∧
          (∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 (referencePlanar_widthPeriodicLift w (w * T)) x‖ₑ ≤
            ENNReal.ofReal a * D (referenceUV_toSquareTorus T (w⁻¹ • x))) ∧
          (∫⁻ z, referenceUV_torusScalarEdgeWeight T (κ * Real.sqrt w) z * D z) ≤
            ENNReal.ofReal u₂ := by
      refine ⟨by rw [hfun]; exact hgA.const_smul (((w : ℂ) ^ 2)⁻¹), D, hDm, ?_, hmass'⟩
      intro x
      rw [hfun, iteratedFDeriv_const_smul_apply hgA.contDiffAt,
        A.iteratedFDeriv_comp_right hC2 x (le_refl _)]
      calc ‖((w ^ 2)⁻¹ : ℂ) • (iteratedFDeriv ℝ 2 g (A x)).compContinuousLinearMap (fun _ => A)‖ₑ
          ≤ ENNReal.ofReal a * ‖iteratedFDeriv ℝ 2 g (A x)‖ₑ := by
            dsimp [a]
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hw, ← inv_pow, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_left₀ (norm_nonneg _) hA 2
        _ ≤ _ := by
          apply mul_le_mul' le_rfl
          simpa [g, A] using hD (w⁻¹ • x)
    obtain ⟨hc, D, hDm, hD, hmass⟩ := hconverted
    refine ⟨hc, fun z => ENNReal.ofReal a * D (referencePlanar_widthTorusBack T w ht hw z),
      measurable_const.mul (hDm.comp (referencePlanar_widthTorusBack_continuous T w ht hw).measurable), ?_, ?_⟩
    · intro x
      dsimp only
      rw [referencePlanar_widthTorusBack_toSquareTorus]
      exact hD x
    · refine (referencePlanar_widthTorus_scaled_majorant_mass T w κ u₂ a ht hw hκ h₂
          (by dsimp [a]; positivity) D hDm hmass).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [show a * ((max 1 w)^2 * (w ^ 2 * u₂)) = (max 1 w)^2 * (w⁻¹ ^ 2 * u₂) by
        dsimp [a]
        field_simp]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmax 2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hw.le) hwInv 2) h₂)
        (by positivity) (by positivity)

end TiltedIsing.Impl.RG
