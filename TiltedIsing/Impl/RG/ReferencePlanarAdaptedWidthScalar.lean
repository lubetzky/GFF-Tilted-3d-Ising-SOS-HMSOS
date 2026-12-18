-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedWidthIntegrability

/-! # Scalar Jacobian for adapted selected measures -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A finite scalar change of the underlying measure scales its vector density. -/
theorem referencePlanar_withDensity_smul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hF : Integrable F μ) :
    (c • μ).withDensityᵥ F = c.toReal • μ.withDensityᵥ F := by
  ext A hA
  rw [withDensityᵥ_apply (hF.smul_measure hc) hA, VectorMeasure.smul_apply,
    withDensityᵥ_apply hF hA, Measure.restrict_smul, integral_smul_measure]

/-- The adapted selected measure has one Jacobian factor per unpinned site. -/
theorem referencePlanar_widthSelectedMeasure_adapted_scalar {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (t : {t // t ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential (fun z => referencePlanar_widthPotential w
        (D.A (s⁻¹ • z))) x * (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    (ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^
      (2*r+q-1)).toReal •
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (referencePlanar_widthSelectedDensity w χ t j h n)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i))) := by
  rw [referencePlanar_widthSelectedMeasure_adapted w hw M h n hh hM χ t j D s hs,
    referencePlanar_pinnedMeasure_site_smul _ _ ENNReal.ofReal_ne_top,
    referencePlanar_withDensity_smul_measure _ _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (referencePlanar_widthSelection_tendsto w hw M h n hM χ t j).1,
    VectorMeasure.map_smul]

/-- The Jacobian scalar is the expected real power. -/
theorem referencePlanar_adaptedJacobian_toReal (D : AdaptedInfraredCutoffData)
    (s : ℝ) (m : ℕ) :
    (ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ m).toReal =
      (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ m := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (abs_nonneg _))]

end TiltedIsing.Impl.RG
