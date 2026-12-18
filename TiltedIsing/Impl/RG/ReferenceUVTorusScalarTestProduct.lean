-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestProjection
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarMass
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct
import Mathlib.Tactic

/-! # Tested quadratic scalar products before external smoothing -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The unsmoothed scalar product pays one translated-test bound
and one smoothed scalar mass. -/
theorem referenceUV_torusScalarSourceProduct_testNorm_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0) (hν : ∀ᵐ x ∂ν.variation, x (.inr 1) = 0) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let D := referenceUV_torusScalarDisplacement L
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j
    referenceUV_torusScalarTestNorm L F ((P μ ν).map D) ≤
      referenceUV_torusScalarTestNorm L F (μ.map D) * (S ν).variation Set.univ := by
  intro D S P
  have := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
  let Y := referenceUV_torusScalarConvolution L (ν.map D) ρ
  have hY : S ν = Y := referenceUV_torusScalarSmoothDisplacement_apply L ρ ν
  have hN := referenceUV_torusScalarSourceProduct_eq_nestedConvolution L v hv hev j μ ν hμ hν
  dsimp only at hN
  change (P μ ν).map D = referenceUV_torusScalarConvolution L (μ.map D)
    (referenceUV_torusScalarConvolution L (ν.map (fun x => -D x)) ρ) at hN
  have he := referenceUV_torusScalarConvolution_map_neg L (ν.map D) ρ
  rw [show ρ.map Neg.neg = ρ from referenceUV_torusPotentialDensity_map_neg_eq L v hv hev] at he
  have hneg : ν.map (fun x => -D x) = (ν.map D).map Neg.neg :=
    (referenceUV_vectorMeasure_map_comp ν D Neg.neg (referenceUV_torusScalarDisplacement_measurable L)
      measurable_neg).symm
  rw [hneg, ← he] at hN
  rw [hN, hY]
  have : IsFiniteMeasure Y.variation := referenceUV_torusScalarConvolution_finiteVariation L (ν.map D) ρ
  have H : (Y.map Neg.neg).variation Set.univ ≤ Y.variation Set.univ := by
    calc
      _ ≤ (Y.variation.map Neg.neg) Set.univ := Measure.le_iff.mp VectorMeasure.variation_map_le _ MeasurableSet.univ
      _ = _ := by rw [Measure.map_apply measurable_neg MeasurableSet.univ]; simp
  exact (referenceUV_torusScalarTestNorm_convolution_le L F hF (μ.map D) (Y.map Neg.neg)).trans
    (mul_le_mul' le_rfl H)

set_option backward.isDefEq.respectTransparency false in
/-- The unsmoothed cutoff product is tested on one input while
the other is smoothed. The cutoff is subtracted before either norm. -/
theorem referenceUV_torusScalarSourceProduct_testDifference_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ μ' ν ν' : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0) (hμ' : ∀ᵐ x ∂μ'.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ x ∂ν.variation, x (.inr 1) = 0) (hν' : ∀ᵐ x ∂ν'.variation, x (.inr 1) = 0) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let D := referenceUV_torusScalarDisplacement L
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j
    let m := fun μ => referenceUV_torusScalarTestNorm L F (μ.map D)
    let y := fun ν => (S ν).variation Set.univ
    m (P μ ν-P μ' ν') ≤ m (μ-μ')*y ν+m μ'*y (ν-ν') := by
  intro D S P m y
  have : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hδμ : ∀ᵐ x ∂(μ-μ').variation, x (.inr 1) = 0 :=
    ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hμ,hμ'⟩)
  have hδν : ∀ᵐ x ∂(ν-ν').variation, x (.inr 1) = 0 :=
    ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hν,hν'⟩)
  have hP : P μ ν-P μ' ν' = P (μ-μ') ν+P μ' (ν-ν') :=
    referenceUV_torusSourceProductPinned_sub_eq (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      L v hv j μ μ' ν ν'
  have h₁ : IsFiniteMeasure (P (μ-μ') ν).variation :=
    referenceUV_torusScalarProduct_finiteVariation L v hv j _ _
  have h₂ : IsFiniteMeasure (P μ' (ν-ν')).variation :=
    referenceUV_torusScalarProduct_finiteVariation L v hv j _ _
  have hsub (a b : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure a.variation] [IsFiniteMeasure b.variation] : m (a+b) ≤ m a+m b := by
    unfold m
    rw [VectorMeasure.map_add]
    exact referenceUV_torusScalarTestNorm_add_le L F hF _ _
  rw [hP]
  exact (hsub _ _).trans (add_le_add
    (referenceUV_torusScalarSourceProduct_testNorm_le L F hF v hv hev j _ _ hδμ hν)
    (referenceUV_torusScalarSourceProduct_testNorm_le L F hF v hv hev j _ _ hμ' hδν))

end TiltedIsing.Impl.RG
