-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProduct
import Mathlib.Tactic

/-! # Taking a cutoff difference of the centered source product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem complex_prod_difference
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ μ' : VectorMeasure X ℂ) (ν ν' : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    μ.prod ν B - μ'.prod ν' B = (μ-μ').prod ν B + μ'.prod (ν-ν') B := by
  intro B
  haveI : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  haveI : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  apply sub_eq_iff_eq_add.mpr
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A D hA hD
  simp only [add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', sub_apply, B]
  ring

private theorem complex_prod_sub_left
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ μ' : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation] [IsFiniteMeasure ν.variation] :
    (μ-μ').prod ν (ContinuousLinearMap.mul ℝ ℂ) =
      μ.prod ν (ContinuousLinearMap.mul ℝ ℂ) - μ'.prod ν (ContinuousLinearMap.mul ℝ ℂ) := by
  haveI : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A D hA hD
  simp only [VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', sub_apply, sub_mul]

/-- The two cutoff values of a pinned source product telescope into
one difference at a time. The relative displacement law is identical
in both products. -/
theorem referenceUV_torusSourceProductPinned_sub_eq
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ μ' : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν ν' : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation] :
    referenceUV_torusSourceProductPinned L v j μ ν - referenceUV_torusSourceProductPinned L v j μ' ν' =
      referenceUV_torusSourceProductPinned L v j (μ-μ') ν +
        referenceUV_torusSourceProductPinned L v j μ' (ν-ν') := by
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let C := fun d => v (referenceUV_toSquareTorus L (-d))
  let ρ := m.withDensityᵥ C
  let B := ContinuousLinearMap.mul ℝ ℂ
  haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hCm : Measurable C := hv.measurable.comp
    ((referenceUV_toSquareTorus_measurable L).comp measurable_neg)
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : Integrable C m := Integrable.of_bound hCm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => hK _ (Set.mem_univ _))
  haveI : IsFiniteMeasure ρ.variation := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ hi]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi.2
  let F := (referenceUV_wrappedCoefficientReanchor L j).comp
    (VectorMeasure.mapGm (referenceUV_restoreSourceProduct j))
  change F (μ.prod (ν.prod ρ B) B) - F (μ'.prod (ν'.prod ρ B) B) =
    F ((μ-μ').prod (ν.prod ρ B) B) + F (μ'.prod ((ν-ν').prod ρ B) B)
  rw [← map_sub, ← map_add, complex_prod_difference]
  have hInner : (ν-ν').prod ρ B = ν.prod ρ B - ν'.prod ρ B := complex_prod_sub_left ν ν' ρ
  rw [hInner]

/-- In a cutoff difference of the centered source products the
weighted budget contains the actual differenced input measures. -/
theorem referenceUV_torusSourceProduct_difference_steinerVariation_le
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ μ' : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν ν' : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    (hm : ∀ᵐ x ∂μ.variation, x (.inr (Fin.last q₁)) = 0)
    (hm' : ∀ᵐ x ∂μ'.variation, x (.inr (Fin.last q₁)) = 0)
    (hn : ∀ᵐ y ∂ν.variation, y (.inr (Fin.last q₂)) = 0)
    (hn' : ∀ᵐ y ∂ν'.variation, y (.inr (Fin.last q₂)) = 0) :
    let K := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    (∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂
      (referenceUV_torusSourceProductPinned L v j μ ν -
        referenceUV_torusSourceProductPinned L v j μ' ν').variation) ≤
      ((∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ-μ').variation) *
        (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂ν.variation) +
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ'.variation) *
        (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂(ν-ν').variation))*K := by
  intro K
  haveI : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  haveI : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hM : ∀ᵐ x ∂(μ-μ').variation, x (.inr (Fin.last q₁)) = 0 :=
    ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hm,hm'⟩)
  have hN : ∀ᵐ y ∂(ν-ν').variation, y (.inr (Fin.last q₂)) = 0 :=
    ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hn,hn'⟩)
  rw [referenceUV_torusSourceProductPinned_sub_eq L v hv j μ μ' ν ν', add_mul]
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans
    ((lintegral_add_measure _ _ _).trans_le (add_le_add
      (referenceUV_torusSourceProduct_steinerVariation_le L κ hκ v hv j (μ-μ') ν hM hn)
      (referenceUV_torusSourceProduct_steinerVariation_le L κ hκ v hv j μ' (ν-ν') hm' hN)))

end TiltedIsing.Impl.RG
