-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectedMeasure

/-! # Adapted selected-measure Jacobian

The adapted coordinate map preserves the anchor and gives every other site
its explicit Jacobian. Integrability is retained as a separate hypothesis.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Specialization of the selected-measure change of variables to the adapted
frame, with the mapped pinned measure written as an explicit product. -/
theorem referencePlanar_selectedMeasure_adapted_of_integrable {r q f : ℕ}
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData)
    (s : ℝ) (hs : 0 < s) (v : ℝ × ℝ → ℂ) (K : Bool → ℝ × ℝ → ℂ)
    (hF : Integrable (fun x => referencePlanar_barePotential v x *
      (referencePlanar_bareSelection χ t j).bandLogDensity K x)
      (Measure.pi (fun i => if i = referenceUV_bareOutputSite t j then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume))) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential (fun z => v (D.A (s⁻¹ • z))) x *
        (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => K ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    ((Measure.pi (fun i => if i = referenceUV_bareOutputSite t j then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume)).withDensityᵥ
      (fun x => referencePlanar_barePotential v x *
        (referencePlanar_bareSelection χ t j).bandLogDensity K x)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i))) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    D.A.toLinearEquiv.toLinearMap.comp (s⁻¹ • LinearMap.id)
  have hm := referencePlanar_adapted_pinnedMeasure_map (referenceUV_bareOutputSite t j) D s hs
  have hmT : (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).map
      (fun x i => T (x i)) =
      Measure.pi (fun i => if i = referenceUV_bareOutputSite t j then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume) := by
    simpa [T] using hm
  have hi : Integrable (fun x => referencePlanar_barePotential v x *
      (referencePlanar_bareSelection χ t j).bandLogDensity K x)
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).map
        (fun x i => T (x i))) := by
    rw [hmT]
    exact hF
  have h := referencePlanar_selectedMeasure_linear_of_integrable χ t j T v K hi
  rw [hmT] at h
  simpa [T, Function.comp_def] using h

end TiltedIsing.Impl.RG
