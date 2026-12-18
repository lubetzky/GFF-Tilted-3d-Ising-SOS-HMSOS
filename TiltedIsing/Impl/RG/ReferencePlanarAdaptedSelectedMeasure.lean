-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectionTransport

/-! # Transport of pinned selected vector measures

This change-of-variables identity retains the full pinned product measure,
including the Dirac anchor and the Jacobian of each unpinned coordinate.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Push a weighted measure through a measurable coordinate map, and then
through an arbitrary measurable output map. -/
theorem referencePlanar_weightedPushforward_of_integrable
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (e : X → Y) (he : Measurable e)
    (p : Y → Z) (hp : Measurable p) (F : Y → ℂ)
    (hF : Integrable F (μ.map e)) :
    (μ.withDensityᵥ (F ∘ e)).map (p ∘ e) = ((μ.map e).withDensityᵥ F).map p := by
  have hi : Integrable (F ∘ e) μ := hF.comp_measurable he
  ext A hA
  rw [VectorMeasure.map_apply _ (hp.comp he) hA, VectorMeasure.map_apply _ hp hA,
    withDensityᵥ_apply hi ((hp.comp he) hA), withDensityᵥ_apply hF (hp hA)]
  change (∫ x, F (e x) ∂μ.restrict (e ⁻¹' (p ⁻¹' A))) =
    ∫ y, F y ∂(μ.map e).restrict (p ⁻¹' A)
  have hm : (μ.restrict (e ⁻¹' (p ⁻¹' A))).map e =
      (μ.map e).restrict (p ⁻¹' A) := (Measure.restrict_map he (hp hA)).symm
  rw [← hm]
  apply (integral_map he.aemeasurable ?_).symm
  rw [hm]
  exact hF.aestronglyMeasurable.restrict

/-- A selected density is transported together with its pinned measure and
reanchored output coordinates.  The density is kept in full, including the
finite logarithmic readout and all potential insertions. -/
theorem referencePlanar_selectedMeasure_linear_of_integrable {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (v : ℝ × ℝ → ℂ) (K : Bool → ℝ × ℝ → ℂ)
    (hF : Integrable (fun x => referencePlanar_barePotential v x *
      (referencePlanar_bareSelection χ s j).bandLogDensity K x)
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).map
        (fun x i => T (x i)))) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
      (fun x => referencePlanar_barePotential (v ∘ T) x *
        (referencePlanar_bareSelection χ s j).bandLogDensity (fun ω z => K ω (T z)) x)).map
          (fun x => referenceUV_reanchor j (fun i => T (x (referenceUV_bareOutputSite s i)))) =
    (((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).map
      (fun x i => T (x i))).withDensityᵥ
      (fun x => referencePlanar_barePotential v x *
        (referencePlanar_bareSelection χ s j).bandLogDensity K x)).map
          (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite s i))) := by
  let e : ReferenceUVBarePositions r q → ReferenceUVBarePositions r q := fun x i => T (x i)
  let p : ReferenceUVBarePositions r q → (Fin f ⊕ Fin q) → ℝ × ℝ :=
    fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite s i))
  have he : Measurable e := by
    dsimp [e]
    fun_prop
  have hp : Measurable p := by
    exact (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  have h := referencePlanar_weightedPushforward_of_integrable
    (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) e he p hp _ hF
  convert h using 1
  congr 2
  funext x
  exact (referencePlanar_selectedDensity_linear χ s j T v K x).symm

end TiltedIsing.Impl.RG
