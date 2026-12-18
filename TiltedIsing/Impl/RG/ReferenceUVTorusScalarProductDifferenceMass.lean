-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import Mathlib.Tactic

/-! # Cutoff differences in the smoothed scalar product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem anchor_scalar_sub
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    ∀ᵐ x ∂(μ-ν).variation, x (.inr 1) = 0 :=
  ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hμ,hν⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The two cutoffs differ by one signed smoothed scalar input at
a time. Smoothing is applied before variation to the differences. -/
theorem referenceUV_torusSmoothedScalarSourceProduct_difference_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ μ' ν ν' : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hμ' : ∀ᵐ x ∂μ'.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0)
    (hν' : ∀ᵐ y ∂ν'.variation, y (.inr 1) = 0) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j
    let mass := fun C => ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S C).variation
    mass (P μ ν - P μ' ν') ≤ mass (μ-μ') * mass ν + mass μ' * mass (ν-ν') := by
  intro S P mass
  haveI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hδμ := anchor_scalar_sub μ μ' hμ hμ'
  have hδν := anchor_scalar_sub ν ν' hν hν'
  have hf : IsFiniteMeasure (P (μ-μ') ν).variation :=
    referenceUV_torusScalarProduct_finiteVariation L v hv j _ _
  have hf' : IsFiniteMeasure (P μ' (ν-ν')).variation :=
    referenceUV_torusScalarProduct_finiteVariation L v hv j _ _
  have hP := referenceUV_torusSourceProductPinned_sub_eq (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    L v hv j μ μ' ν ν'
  change P μ ν - P μ' ν' = P (μ-μ') ν + P μ' (ν-ν') at hP
  rw [hP]
  have hA : mass (P (μ-μ') ν) ≤ mass (μ-μ') * mass ν := by
    let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
    unfold mass
    rw [referenceUV_torusScalarSmoothDisplacement_apply L ρ,
      referenceUV_torusScalarSmoothDisplacement_apply L ρ,
      referenceUV_torusScalarSmoothDisplacement_apply L ρ]
    exact referenceUV_torusSmoothedScalarSourceProduct_weightedVariation_le L κ hκ v hv hev j
      (μ-μ') ν hδμ hν
  have hB : mass (P μ' (ν-ν')) ≤ mass μ' * mass (ν-ν') := by
    let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
    unfold mass
    rw [referenceUV_torusScalarSmoothDisplacement_apply L ρ,
      referenceUV_torusScalarSmoothDisplacement_apply L ρ,
      referenceUV_torusScalarSmoothDisplacement_apply L ρ]
    exact referenceUV_torusSmoothedScalarSourceProduct_weightedVariation_le L κ hκ v hv hev j
      μ' (ν-ν') hμ' hδν
  have ha (U V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) : mass (U+V) ≤ mass U + mass V := by
    unfold mass
    rw [map_add]
    exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  exact (ha _ _).trans (add_le_add hA hB)

end TiltedIsing.Impl.RG
