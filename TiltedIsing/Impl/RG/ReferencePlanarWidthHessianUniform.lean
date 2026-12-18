-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthWeight
import Mathlib.Tactic

/-! # Uniform Hessian majorant under width rescaling -/

public section
open MeasureTheory
open scoped ENNReal ContDiff
namespace TiltedIsing.Impl.RG

/-- The rescaled Hessian has a unit-frame majorant whose weighted mass is
uniform in the side. The weight exponent accounts for the fixed dilation. -/
theorem referencePlanar_widthPeriodicLift_hessian_uniform (w κ : ℝ)
    (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ v₂ : ℝ, 0 ≤ v₂ ∧ ∀ (L : ℝ) [Fact (0 < L / w)] (hL : w ≤ L),
      ContDiff ℝ 2 (referencePlanar_widthPeriodicLift w L) ∧
      ∃ D : ReferenceUVSquareTorus (L / w) → ℝ≥0∞, Measurable D ∧
        (∀ x : ℝ × ℝ,
          ‖iteratedFDeriv ℝ 2 (referencePlanar_widthPeriodicLift w L) x‖ₑ ≤
            ENNReal.ofReal ((w ^ 2)⁻¹ * (w⁻¹)^2) *
              D (referenceUV_toSquareTorus (L / w) (w⁻¹ • x))) ∧
        (∫⁻ z, referenceUV_torusScalarEdgeWeight (L / w) (κ * Real.sqrt w) z * D z) ≤
          ENNReal.ofReal v₂ := by
  obtain ⟨vInf, v₁, v₂, _, _, hv₂, hv⟩ :=
    referenceUV_gaussianTorusPotential_bounds (κ * Real.sqrt w)
      (mul_nonneg hκ (Real.sqrt_nonneg _))
  refine ⟨v₂, hv₂, ?_⟩
  intro L _ hL
  have hside : 1 ≤ L / w := (one_le_div hw).2 hL
  obtain ⟨hC2, D, hDm, hD, hmass⟩ := (hv (L / w) hside).hessian
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let g := referenceUV_gaussianTorusPotential (L / w) ∘ referenceUV_toSquareTorus (L / w)
  have hfun : referencePlanar_widthPeriodicLift w L = ((w ^ 2)⁻¹ : ℂ) • (g ∘ A) := by
    funext x
    simp [referencePlanar_widthPeriodicLift, g, A]
  have hgA : ContDiff ℝ 2 (g ∘ A) := hC2.comp A.contDiff
  have hA : ‖A‖ ≤ w⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
    exact mul_le_of_le_one_right (inv_pos.mpr hw).le (ContinuousLinearMap.norm_id_le)
  refine ⟨by rw [hfun]; exact hgA.const_smul (((w : ℂ) ^ 2)⁻¹), D, hDm, ?_, hmass⟩
  intro x
  rw [hfun, iteratedFDeriv_const_smul_apply hgA.contDiffAt,
    A.iteratedFDeriv_comp_right hC2 x (le_refl _)]
  calc ‖((w ^ 2)⁻¹ : ℂ) • (iteratedFDeriv ℝ 2 g (A x)).compContinuousLinearMap (fun _ => A)‖ₑ
      ≤ ENNReal.ofReal ((w ^ 2)⁻¹ * (w⁻¹)^2) * ‖iteratedFDeriv ℝ 2 g (A x)‖ₑ := by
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

/-- A unit-frame majorant with bounded weighted mass retains a uniform
weighted bound after transport to the width-scaled torus. -/
theorem referencePlanar_widthTorus_majorant_mass (L w κ B : ℝ)
    [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) [Fact (0 < w * L)]
    (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (D : ReferenceUVSquareTorus L → ℝ≥0∞) (hD : Measurable D)
    (hmass : (∫⁻ z, referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w) z * D z)
      ≤ ENNReal.ofReal B) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight (w * L) κ z *
      D (referencePlanar_widthTorusBack L w hL hw z)) ≤
      ENNReal.ofReal ((max 1 w)^2 * (w^2 * B)) := by
  calc
    _ ≤ ENNReal.ofReal ((max 1 w)^2) * (ENNReal.ofReal (w^2) *
        ∫⁻ z, referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt w) z * D z) :=
      referencePlanar_widthTorus_weighted_lintegral L w κ hL hw hκ D hD
    _ ≤ ENNReal.ofReal ((max 1 w)^2) * (ENNReal.ofReal (w^2) *
        ENNReal.ofReal B) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg w), ← ENNReal.ofReal_mul (sq_nonneg (max 1 w))]

end TiltedIsing.Impl.RG
