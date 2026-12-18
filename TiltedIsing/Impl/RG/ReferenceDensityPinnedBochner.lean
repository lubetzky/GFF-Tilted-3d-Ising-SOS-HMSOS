-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityVectorDensityIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import Mathlib.Tactic

/-! # Moving the bare vector integral to pinned torus Haar -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The pinned vector measure integrates a function of torus positions
as an ordinary Haar integral with the actual product of potentials. -/
theorem referenceDensityBarePinnedMeasure_integral_quotient
    {r m : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (j : Fin (2*r+m))
    (F : (Fin (2*r+m) → ReferenceUVSquareTorus L) → ℂ) (hF : Continuous F) :
    let Q := fun (x : ReferenceUVBarePositions r m) i => referenceUV_toSquareTorus L (x i)
    let P := fun (z : Fin (2*r+m) → ReferenceUVSquareTorus L) =>
      ∏ i : Fin r, v (z (referenceUV_barePair i 0) - z (referenceUV_barePair i 1))
    (∫ᵛ x, F (Q x) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_barePinnedMeasure L v j]) =
      ∫ z, F z * P z ∂referenceUV_pinnedHaar (volume : Measure (ReferenceUVSquareTorus L)) j := by
  intro Q P
  let μ := referenceUV_bareHaarOnLift L j
  let ν := referenceUV_pinnedHaar (volume : Measure (ReferenceUVSquareTorus L)) j
  have hQ : Measurable Q :=
    Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i)
  have hmap : μ.map Q = ν := referenceUV_bareHaarOnLift_map L j
  have hP : Continuous P := by
    refine continuous_finsetProd _ fun i _ => hv.comp ?_
    exact (continuous_apply _).sub (continuous_apply _)
  have : IsFiniteMeasure ν := by
    let μ₁ (i : Fin (2*r+m)) : Measure (ReferenceUVSquareTorus L) :=
      if i = j then Measure.dirac 0 else volume
    have (i : Fin (2*r+m)) : IsFiniteMeasure (μ₁ i) := by
      by_cases hi : i = j <;> simp [μ₁, hi] <;> infer_instance
    change IsFiniteMeasure (Measure.pi μ₁)
    infer_instance
  have hiP : Integrable P ν := hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (P ∘ Q) μ :=
    (hmap.symm ▸ hiP : Integrable P (μ.map Q)).comp_aemeasurable hQ.aemeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  change (∫ᵛ x, F (Q x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ (P ∘ Q)]) = _
  refine (referenceDensity_integral_withDensityVec μ (P ∘ Q) hi (F ∘ Q)
    (hF.measurable.comp hQ) C (fun x => hC (Q x) (Set.mem_univ _))).trans ?_
  have hFP : AEStronglyMeasurable (fun z => F z * P z) (μ.map Q) :=
    (hF.mul hP).aestronglyMeasurable
  exact (integral_map hQ.aemeasurable hFP).symm.trans (by rw [hmap])

end TiltedIsing.Impl.RG
