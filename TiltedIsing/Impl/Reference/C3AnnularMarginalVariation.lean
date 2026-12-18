-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedAnnularMarks
public import TiltedIsing.Impl.RG.ReferenceUVContinuumBBF
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation

/-! # Variation of the signed difference of two marked marginals -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Taking a weighted marginal against the same exterior test at the
two cutoffs bounds the variation by the signed difference of the
underlying coefficient measures. The estimate can restrict the
outgoing measure to the tested relative positions. -/
theorem packet7C3_marginalDifference_weightedVariation_le
    {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype A]
    (μ ν : A → VectorMeasure X ℂ) (D : A → X → ℂ)
    (hμ : ∀ a, (μ a).Integrable (D a)) (hν : ∀ a, (ν a).Integrable (D a))
    (p : X → Y) (hp : Measurable p) (w : Y → ℝ≥0∞) (hw : Measurable w)
    (W : X → ℝ≥0∞) (hW : Measurable W) (hwp : ∀ x, w (p x) ≤ W x)
    (K : ℝ≥0∞) (hK : ∀ a x, ‖D a x‖ₑ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫⁻ y, w y ∂((∑ a, ((μ a).withDensity (D a) B).map p) -
      (∑ a, ((ν a).withDensity (D a) B).map p)).variation) ≤
      K * ∑ a, ∫⁻ x, W x ∂(μ a - ν a).variation := by
  intro B
  have hdiff (a : A) :
      ((μ a).withDensity (D a) B).map p - ((ν a).withDensity (D a) B).map p =
        (((μ a - ν a).withDensity (D a) B).map p) := by
    ext S hS
    rw [sub_apply, VectorMeasure.map_apply _ hp hS,
      VectorMeasure.map_apply _ hp hS, VectorMeasure.map_apply _ hp hS,
      VectorMeasure.withDensity_apply (hμ a), VectorMeasure.withDensity_apply (hν a),
      VectorMeasure.withDensity_apply ((hμ a).sub_vectorMeasure (hν a))]
    simp only [VectorMeasure.restrict_sub]
    exact (VectorMeasure.integral_sub_vectorMeasure (hμ a).restrict (hν a).restrict).symm
  rw [← Finset.sum_sub_distrib]
  simp_rw [hdiff]
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ
    (fun a => ((μ a - ν a).withDensity (D a) B).map p) w).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    referenceUV_projectWeightedVariation_of_bound (μ a - ν a) (D a)
      ((hμ a).sub_vectorMeasure (hν a)) p hp w W hw hW hwp K (hK a)

/-- Once the two signed marginals have been identified as densities,
the same bound is an `L¹` estimate of their actual difference. -/
theorem packet7C3_marginalDensityDifference_lintegral_le
    {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype A]
    (μ ν : A → VectorMeasure X ℂ) (D : A → X → ℂ)
    (hμ : ∀ a, (μ a).Integrable (D a)) (hν : ∀ a, (ν a).Integrable (D a))
    (p : X → Y) (hp : Measurable p) (m : Measure Y)
    (f g : Y → ℂ) (hf : Integrable f m) (hg : Integrable g m)
    (U : Set Y) (hU : MeasurableSet U)
    (K : ℝ≥0∞) (hK : ∀ a x, ‖D a x‖ₑ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∑ a, ((μ a).withDensity (D a) B).map p) = m.withDensityᵥ f →
    (∑ a, ((ν a).withDensity (D a) B).map p) = m.withDensityᵥ g →
    (∫⁻ y, ‖f y - g y‖ₑ ∂(m.restrict U)) ≤
      K * ∑ a, (μ a - ν a).variation (p ⁻¹' U) := by
  intro B hF hG
  let w := U.indicator (fun _ : Y => (1 : ℝ≥0∞))
  let W := (p ⁻¹' U).indicator (fun _ : X => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator hU
  have hW : Measurable W := measurable_const.indicator (hp hU)
  have H := packet7C3_marginalDifference_weightedVariation_le μ ν D hμ hν p hp w hw W hW
    (fun x => le_of_eq (by classical simp [w, W, Set.indicator_apply])) K hK
  dsimp only at H
  rw [hF, hG, ← withDensityᵥ_sub hf hg, Measure.variation_withDensityᵥ (hf.sub hg)] at H
  simpa only [w, W, lintegral_indicator hU, lintegral_indicator (hp hU), lintegral_one,
    Measure.restrict_apply_univ, withDensity_apply _ hU, Pi.sub_apply] using H

end TiltedIsing.Impl.Reference
