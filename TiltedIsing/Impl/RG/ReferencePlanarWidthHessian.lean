-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthPeriodization
import Mathlib.Tactic

/-! # Hessian under fixed-width rescaling

The width-dependent periodization is a rescaling of the unit-width one.
This gives its smoothness and a pointwise Hessian majorant in the unit torus
coordinates. The weighted integral of this majorant remains to be estimated.
-/

public section
open MeasureTheory
open scoped ENNReal ContDiff
namespace TiltedIsing.Impl.RG

/-- The lifted width-`w` periodization is twice continuously differentiable,
with its Hessian controlled by the rescaled unit-width Hessian majorant. -/
theorem referencePlanar_widthPeriodicLift_hessian (w L κ : ℝ)
    (hw : 0 < w) (hL : w ≤ L) (hκ : 0 ≤ κ) :
    ContDiff ℝ 2 (referencePlanar_widthPeriodicLift w L) ∧
    ∃ D : ReferenceUVSquareTorus (L / w) → ℝ≥0∞, Measurable D ∧
      ∀ x : ℝ × ℝ,
        ‖iteratedFDeriv ℝ 2 (referencePlanar_widthPeriodicLift w L) x‖ₑ ≤
          ENNReal.ofReal ((w ^ 2)⁻¹ * (w⁻¹)^2) *
            D (referenceUV_toSquareTorus (L / w) (w⁻¹ • x)) := by
  have hside : 1 ≤ L / w := (one_le_div hw).2 hL
  letI : Fact (0 < L / w) := ⟨div_pos (lt_of_lt_of_le hw hL) hw⟩
  obtain ⟨vInf, v₁, v₂, _, _, _, hv⟩ := referenceUV_gaussianTorusPotential_bounds κ hκ
  obtain ⟨hC2, D, hDm, hD, _⟩ := (hv (L / w) hside).hessian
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
  refine ⟨by rw [hfun]; exact hgA.const_smul (((w : ℂ) ^ 2)⁻¹), D, hDm, ?_⟩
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

/-- The stretched-exponential edge weight scales with a fixed width at the
cost of a width-dependent constant and a rescaled exponent. -/
theorem referencePlanar_edgeWeight_scale (w κ r : ℝ)
    (hw : 0 ≤ w) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    referenceUV_edgeWeight κ (w * r) ≤
      (max 1 w)^2 * referenceUV_edgeWeight (κ * Real.sqrt w) r := by
  unfold referenceUV_edgeWeight
  have hm : 1 ≤ max 1 w := le_max_left _ _
  have hw' : w ≤ max 1 w := le_max_right _ _
  have hp : 1 + w * r ≤ max 1 w * (1 + r) := by
    nlinarith
  have hs : Real.sqrt (w * r) = Real.sqrt w * Real.sqrt r := Real.sqrt_mul hw r
  rw [hs]
  have he : 2 * κ * (Real.sqrt w * Real.sqrt r) =
      2 * (κ * Real.sqrt w) * Real.sqrt r := by ring
  rw [he]
  calc (1 + w * r)^2 * Real.exp (2 * (κ * Real.sqrt w) * Real.sqrt r)
      ≤ (max 1 w * (1 + r))^2 * Real.exp (2 * (κ * Real.sqrt w) * Real.sqrt r) := by
        gcongr
    _ = (max 1 w)^2 * ((1 + r)^2 * Real.exp (2 * (κ * Real.sqrt w) * Real.sqrt r)) := by ring

end TiltedIsing.Impl.RG
