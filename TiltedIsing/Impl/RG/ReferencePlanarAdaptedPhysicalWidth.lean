-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedWidthScalar
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGaussianMultiplier

/-! # Selected measure at the physical Gaussian width

The scalar change of variables is specialized to the width mandated.
This is one ingredient of the model identification; it does not include
transport of the covariance's field factors.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The selected measure at the transported physical width has the explicit
real Jacobian factor. -/
theorem referencePlanar_physicalWidth_selectedMeasure {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential
        (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
        (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (referencePlanar_widthSelectedDensity (s / Real.sqrt Δ) χ t j h n)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i))) := by
  have hw : 0 < s / Real.sqrt Δ := div_pos hs (Real.sqrt_pos.2 hΔ)
  simpa only [referencePlanar_adaptedJacobian_toReal] using
    referencePlanar_widthSelectedMeasure_adapted_scalar (s / Real.sqrt Δ) hw M h n hh hM
      χ t j D s hs

end TiltedIsing.Impl.RG
