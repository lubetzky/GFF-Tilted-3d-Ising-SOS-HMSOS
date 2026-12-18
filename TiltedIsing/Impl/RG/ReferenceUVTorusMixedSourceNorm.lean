-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceAttachmentNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceAttachmentSwap
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import Mathlib.Tactic

/-! # Weighted bounds for both ordered one-source derivative products -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem scalarSourcePosition_map
    (L : ℝ) (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure ν.variation] (hν : ∀ᵐ x ∂ν.variation, x (.inr 1) = 0) :
    ν.map (fun y => referenceUV_toSquareTorus L (y (.inr 0))) =
      (ν.map (referenceUV_torusScalarDisplacement L)).map Neg.neg := by
  let Q := referenceUV_toSquareTorus L
  let D := referenceUV_torusScalarDisplacement L
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  rw [referenceUV_vectorMeasure_map_comp _ D Neg.neg hD measurable_neg]
  apply referenceUV_vectorMeasure_map_eq_of_ae
  · exact (referenceUV_toSquareTorus_measurable L).comp
      (measurable_pi_apply (Sum.inr 0 : Fin 0 ⊕ Fin 2))
  · exact measurable_neg.comp hD
  · filter_upwards [hν] with x hx
    change Q (x (.inr 0)) = -Q (x (.inr 1)-x (.inr 0))
    rw [hx, zero_sub]
    change Q (x (.inr 0)) = -(-Q (x (.inr 0)))
    rw [neg_neg]

/-- The actual mixed product is bounded by the marked fermion
coefficient and the smoothed scalar coefficient, with no unsmoothed
scalar variation on the right side. -/
theorem referenceUV_torusSourceProduct_scalarRight_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 2) (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 0) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let D := referenceUV_torusScalarDisplacement L
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let e := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      L v (.inl j) μ ν).variation) ≤
      (∫⁻ x, w x ∂μ.variation) * ∫⁻ u, e u ∂(referenceUV_torusScalarConvolution L (ν.map D) ρ).variation := by
  intro ρ D w e
  haveI : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let N := referenceUV_torusScalarConvolution L (ν.map D) ρ
  haveI : IsFiniteMeasure N.variation := referenceUV_torusScalarConvolution_finiteVariation L (ν.map D) ρ
  have hExact := referenceUV_torusSourceProduct_scalarRight_eq_attach L v hv hev j μ ν
  dsimp only at hExact
  rw [scalarSourcePosition_map L ν hν] at hExact
  have hR := referenceUV_torusScalarConvolution_map_neg L (ν.map D) ρ
  have hρ : ρ.map Neg.neg = ρ := referenceUV_torusPotentialDensity_map_neg_eq L v hv hev
  rw [hρ] at hR
  change N.map Neg.neg = referenceUV_torusScalarConvolution L ((ν.map D).map Neg.neg) ρ at hR
  rw [← hR] at hExact
  rw [hExact]
  exact (referenceUV_torusAttachScalarSource_weightedVariation_le L κ hκ j μ (N.map Neg.neg) hμ).trans
    (mul_le_mul' le_rfl (referenceUV_torusScalarEdgeVariation_map_neg_le L κ N))

/-- The other ordered term of the one-source derivative has the
same marked fermion and smoothed scalar variation bound. -/
theorem referenceUV_torusSourceProduct_scalarLeft_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 2) (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 0) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let D := referenceUV_torusScalarDisplacement L
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let e := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      L v (.inl j) ν μ).variation) ≤
      (∫⁻ x, w x ∂μ.variation) * ∫⁻ u, e u ∂(referenceUV_torusScalarConvolution L (ν.map D) ρ).variation := by
  intro ρ D w e
  rw [referenceUV_torusSourceProduct_scalarLeft_eq_right L v hv hev j μ ν]
  exact referenceUV_torusSourceProduct_scalarRight_weightedVariation_le L κ hκ v hv hev j μ ν hμ hν

end TiltedIsing.Impl.RG
