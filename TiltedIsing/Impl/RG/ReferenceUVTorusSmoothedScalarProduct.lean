-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolutionAssoc
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # The scalar product estimate with smoothing placed before variation -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Reflection cannot increase the scalar weighted variation. -/
theorem referenceUV_torusScalarEdgeVariation_map_neg_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    let w := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ x, w x ∂(μ.map Neg.neg).variation) ≤ ∫⁻ x, w x ∂μ.variation := by
  intro w
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map (referenceUV_torusScalarEdgeWeight_measurable L κ) measurable_neg]
  exact lintegral_congr (fun x => by simp [w, referenceUV_torusScalarEdgeWeight])

private theorem squareTorus_neg_preserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus L)) volume := by
  let Q := referenceUV_toSquareTorus L
  let C := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let m := (volume : Measure (ℝ × ℝ)).restrict C
  have hQ : MeasurePreserving Q m volume := referenceUV_squareCell_measurePreserving L
  have hV : MeasurePreserving Neg.neg (volume : Measure (ℝ × ℝ)) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hC : (Neg.neg : (ℝ × ℝ) → ℝ × ℝ) ⁻¹' C = C := by
    ext x
    simp [C, Metric.mem_closedBall, dist_zero_right, norm_neg]
  have hm : MeasurePreserving Neg.neg m m := by
    refine ⟨measurable_neg, ?_⟩
    change Measure.map Neg.neg (volume.restrict C) = volume.restrict C
    conv_lhs => rw [← hC]
    rw [← Measure.restrict_map measurable_neg measurableSet_closedBall, hV.map_eq]
  have h := (hQ.comp hm).map_eq
  change Measure.map (Neg.neg ∘ Q) m = volume at h
  rw [← Measure.map_map measurable_neg hQ.measurable, hQ.map_eq] at h
  exact ⟨measurable_neg, h⟩

/-- An even potential density is invariant under torus reflection. -/
theorem referenceUV_torusPotentialDensity_map_neg_eq
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ x, v (-x) = v x) :
    let m : Measure (ReferenceUVSquareTorus L) := volume
    (m.withDensityᵥ v).map Neg.neg = m.withDensityᵥ v := by
  intro m
  have hm : MeasurePreserving Neg.neg m m := squareTorus_neg_preserving L
  have hi : Integrable v m :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (v ∘ Neg.neg) m := hm.integrable_comp_of_integrable hi
  have h : v ∘ Neg.neg = v := funext hev
  ext S hS
  rw [VectorMeasure.map_apply _ measurable_neg hS, ← h,
    withDensityᵥ_apply he (measurable_neg hS), h, withDensityᵥ_apply hi hS,
    ← hm.map_eq, Measure.restrict_map measurable_neg hS]
  rw [integral_map measurable_neg.aemeasurable hv.measurable.aestronglyMeasurable, hm.map_eq]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (hev z).symm

set_option backward.isDefEq.respectTransparency false in
/-- Convolution by the potential of the actual scalar product
is exactly the convolution of its two separately smoothed inputs.
The second input carries the reflection of the ordered displacement. -/
theorem referenceUV_torusSmoothedScalarSourceProduct_eq
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation]
    [IsFiniteMeasure (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) L v j μ ν).variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let D := referenceUV_torusScalarDisplacement L
    let S := referenceUV_torusScalarConvolution L (μ.map D) ρ
    let T := referenceUV_torusScalarConvolution L (ν.map D) ρ
    letI := referenceUV_torusScalarConvolution_finiteVariation L (μ.map D) ρ
    letI := referenceUV_torusScalarConvolution_finiteVariation L (ν.map D) ρ
    referenceUV_torusScalarConvolution L
      ((referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
        L v j μ ν).map D) ρ =
      referenceUV_torusScalarConvolution L S (T.map Neg.neg) := by
  intro ρ D S T
  let A := μ.map D
  let C := ν.map D
  let C' := ν.map (fun x => -D x)
  let V := referenceUV_torusScalarConvolution L C' ρ
  haveI : IsFiniteMeasure V.variation := referenceUV_torusScalarConvolution_finiteVariation L C' ρ
  haveI : IsFiniteMeasure S.variation := referenceUV_torusScalarConvolution_finiteVariation L A ρ
  haveI : IsFiniteMeasure T.variation := referenceUV_torusScalarConvolution_finiteVariation L C ρ
  have hC : C.map Neg.neg = C' := by
    change (ν.map D).map Neg.neg = ν.map (Neg.neg ∘ D)
    exact referenceUV_vectorMeasure_map_comp ν D Neg.neg
      (referenceUV_torusScalarDisplacement_measurable L) measurable_neg
  have hV : T.map Neg.neg = V := by
    change (referenceUV_torusScalarConvolution L C ρ).map Neg.neg = _
    rw [referenceUV_torusScalarConvolution_map_neg, hC, referenceUV_torusPotentialDensity_map_neg_eq L v hv hev]
  have h := referenceUV_torusScalarSourceProduct_eq_nestedConvolution L v hv hev j μ ν hμ hν
  change (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    L v j μ ν).map D = referenceUV_torusScalarConvolution L A V at h
  rw [h, hV]
  calc
    _ = referenceUV_torusScalarConvolution L A (referenceUV_torusScalarConvolution L V ρ) :=
      referenceUV_torusScalarConvolution_assoc L A V ρ
    _ = referenceUV_torusScalarConvolution L A (referenceUV_torusScalarConvolution L ρ V) := by
      rw [referenceUV_torusScalarConvolution_comm L V ρ]
    _ = _ := (referenceUV_torusScalarConvolution_assoc L A ρ V).symm

/-- After the signed convolution identity, the norm of the smoothed
actual product is bounded by the two smoothed input masses. -/
theorem referenceUV_torusSmoothedScalarSourceProduct_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation]
    [IsFiniteMeasure (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) L v j μ ν).variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let D := referenceUV_torusScalarDisplacement L
    let w := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(referenceUV_torusScalarConvolution L
      ((referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
        L v j μ ν).map D) ρ).variation) ≤
      (∫⁻ z, w z ∂(referenceUV_torusScalarConvolution L (μ.map D) ρ).variation) *
      (∫⁻ z, w z ∂(referenceUV_torusScalarConvolution L (ν.map D) ρ).variation) := by
  intro ρ D w
  let S := referenceUV_torusScalarConvolution L (μ.map D) ρ
  let T := referenceUV_torusScalarConvolution L (ν.map D) ρ
  haveI : IsFiniteMeasure S.variation := referenceUV_torusScalarConvolution_finiteVariation L (μ.map D) ρ
  haveI : IsFiniteMeasure T.variation := referenceUV_torusScalarConvolution_finiteVariation L (ν.map D) ρ
  have h := referenceUV_torusSmoothedScalarSourceProduct_eq L v hv hev j μ ν hμ hν
  dsimp only at h
  rw [h]
  exact (referenceUV_torusScalarConvolution_weightedVariation_le L κ hκ S (T.map Neg.neg)).trans
    (mul_le_mul' le_rfl (referenceUV_torusScalarEdgeVariation_map_neg_le L κ T))

end TiltedIsing.Impl.RG
