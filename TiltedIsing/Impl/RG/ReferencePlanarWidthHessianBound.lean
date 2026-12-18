-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthHessianUniform
import Mathlib.Tactic

/-! # Side-uniform weighted Hessian bound for the width-rescaled potential -/

public section
open MeasureTheory
open scoped ENNReal ContDiff
namespace TiltedIsing.Impl.RG

/-- Multiplying the transported Hessian majorant by its width-dependent
prefactor preserves a side-uniform weighted mass bound. -/
theorem referencePlanar_widthTorus_scaled_majorant_mass (L w κ B a : ℝ)
    [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)]
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (D : ReferenceUVSquareTorus L → ℝ≥0∞) (hD : Measurable D)
    (hmass : (∫⁻ z, referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w) z * D z)
      ≤ ENNReal.ofReal B) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * L) κ z *
      (ENNReal.ofReal a * D (referencePlanar_widthTorusBack L w hL hw z))) ≤
      ENNReal.ofReal (a * ((max 1 w)^2 * (w^2 * B))) := by
  calc
    _ = ENNReal.ofReal a * (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * L) κ z *
        D (referencePlanar_widthTorusBack L w hL hw z)) := by
          simp_rw [← mul_assoc, mul_comm (referenceUV_torusScalarEdgeWeight _ _ _) (ENNReal.ofReal a), mul_assoc]
          rw [lintegral_const_mul'']
          exact ((referenceUV_torusScalarEdgeWeight_measurable _ _).mul
            (hD.comp (referencePlanar_widthTorusBack_continuous L w hL hw).measurable)).aemeasurable
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal ((max 1 w)^2 * (w^2 * B)) := by
      gcongr
      exact referencePlanar_widthTorus_majorant_mass L w κ B hL hw hκ hB D hD hmass
    _ = _ := by rw [← ENNReal.ofReal_mul ha]

/-- The width-rescaled periodic potential has a Hessian majorant on the
physical torus, with a weighted mass bound uniform in its side. Writing the
side as `w * T` keeps the two quotient types definitionally aligned. -/
theorem referencePlanar_widthPeriodicLift_hessian_physical (w κ : ℝ)
    (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)],
      1 ≤ T → ContDiff ℝ 2 (referencePlanar_widthPeriodicLift w (w * T)) ∧
      ∃ D : ReferenceUVSquareTorus (w * T) → ℝ≥0∞, Measurable D ∧
        (∀ x : ℝ × ℝ,
          ‖iteratedFDeriv ℝ 2 (referencePlanar_widthPeriodicLift w (w * T)) x‖ₑ ≤
            D (referenceUV_toSquareTorus (w * T) x)) ∧
        (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * T) κ z * D z) ≤
          ENNReal.ofReal B := by
  obtain ⟨vInf, v₁, v₂, _, _, hv₂, hv⟩ :=
    referenceUV_gaussianTorusPotential_bounds (κ * Real.sqrt w)
      (mul_nonneg hκ (Real.sqrt_nonneg _))
  let a : ℝ := (w ^ 2)⁻¹ * (w⁻¹)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a * ((max 1 w)^2 * (w^2 * v₂)), by positivity, ?_⟩
  intro T hT hwT hT₁
  have ht : 0 < T := hT.out
  have hside : w ≤ w * T := by nlinarith
  have heq : w * T / w = T := by field_simp
  letI : Fact (0 < w * T / w) := ⟨by rw [heq]; exact ht⟩
  obtain ⟨hC2, D, hDm, hD, hmass⟩ := (hv T hT₁).hessian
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
          ENNReal.ofReal v₂ := by
    refine ⟨by rw [hfun]; exact hgA.const_smul (((w : ℂ) ^ 2)⁻¹), D, hDm, ?_, hmass⟩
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
  · exact referencePlanar_widthTorus_scaled_majorant_mass T w κ v₂ a ht hw hκ hv₂ ha D hDm hmass

end TiltedIsing.Impl.RG
