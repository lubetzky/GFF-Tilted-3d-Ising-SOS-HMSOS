-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMixedSourceNorm
import Mathlib.Tactic

/-! # Signed cutoff differences in the one-source product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem anchor_difference_ae
    {I : Type*} [Fintype I] (i : I)
    (μ ν : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hμ : ∀ᵐ x ∂μ.variation, x i = 0) (hν : ∀ᵐ x ∂ν.variation, x i = 0) :
    ∀ᵐ x ∂(μ-ν).variation, x i = 0 :=
  ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hμ,hν⟩)

set_option backward.isDefEq.respectTransparency false in
/-- In either ordering of the one-source product, the cutoff is
subtracted on one input at a time. The scalar difference is smoothed
as a signed measure before variation. -/
theorem referenceUV_torusSourceProduct_mixedDifference_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 2)
    (μ μ' : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (ν ν' : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 0) = 0)
    (hμ' : ∀ᵐ x ∂μ'.variation, x (.inr 0) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0)
    (hν' : ∀ᵐ y ∂ν'.variation, y (.inr 1) = 0) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let P := referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j)
    let Q := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j)
    let t := fun U => ∫⁻ x, w x ∂(U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ).variation
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let y := fun V => ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S V).variation
    t (P μ ν-P μ' ν') ≤ t (μ-μ')*y ν+t μ'*y (ν-ν') ∧
      t (Q ν μ-Q ν' μ') ≤ t (μ-μ')*y ν+t μ'*y (ν-ν') := by
  intro w P Q t S y
  have := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hP : P μ ν-P μ' ν' = P (μ-μ') ν+P μ' (ν-ν') :=
    referenceUV_torusSourceProductPinned_sub_eq (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      L v hv (.inl j) μ μ' ν ν'
  have hQ : Q ν μ-Q ν' μ' = P μ ν-P μ' ν' := by
    rw [show Q ν μ = P μ ν from referenceUV_torusSourceProduct_scalarLeft_eq_right L v hv hev j μ ν,
      show Q ν' μ' = P μ' ν' from referenceUV_torusSourceProduct_scalarLeft_eq_right L v hv hev j μ' ν']
  have hs (a : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure a.variation] :
      S a = referenceUV_torusScalarConvolution L (a.map (referenceUV_torusScalarDisplacement L))
        (volume.withDensityᵥ v) := referenceUV_torusScalarSmoothDisplacement_apply L _ a
  have hδμ : ∀ᵐ x ∂(μ-μ').variation, x (.inr 0) = 0 :=
    anchor_difference_ae (I := Fin 2 ⊕ Fin 1) (.inr 0) μ μ' hμ hμ'
  have hδν : ∀ᵐ x ∂(ν-ν').variation, x (.inr 1) = 0 :=
    anchor_difference_ae (I := Fin 0 ⊕ Fin 2) (.inr 1) ν ν' hν hν'
  have hA := referenceUV_torusSourceProduct_scalarRight_weightedVariation_le L κ hκ v hv hev j
    (μ-μ') ν hδμ hν
  have hB := referenceUV_torusSourceProduct_scalarRight_weightedVariation_le L κ hκ v hv hev j
    μ' (ν-ν') hμ' hδν
  dsimp only at hA hB
  rw [← hs ν] at hA
  rw [← hs (ν-ν')] at hB
  have H : t (P μ ν-P μ' ν') ≤ t (μ-μ')*y ν+t μ'*y (ν-ν') := by
    rw [hP]
    have ha : t (P (μ-μ') ν+P μ' (ν-ν')) ≤ t (P (μ-μ') ν)+t (P μ' (ν-ν')) :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    exact ha.trans (add_le_add hA hB)
  exact ⟨H, by rw [hQ]; exact H⟩

end TiltedIsing.Impl.RG
