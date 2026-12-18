-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDisplacement
import Mathlib.Tactic

/-! # Linearity of smoothing before taking cutoff differences -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Right convolution by a fixed finite scalar measure is linear in
the signed input, so it carries cutoff differences before variation. -/
@[expose] noncomputable def referenceUV_torusScalarRightConvolve (L : ℝ) [Fact (0 < L)]
    (ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure ρ.variation] :
    VectorMeasure (ReferenceUVSquareTorus L) ℂ →ₗ[ℂ]
      VectorMeasure (ReferenceUVSquareTorus L) ℂ := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (p : G × G) := p.1+p.2
  refine { toFun := fun μ => (μ.prod ρ B).map A
           map_add' := ?_
           map_smul' := ?_ }
  · intro μ ν
    have h : (μ+ν).prod ρ B = μ.prod ρ B + ν.prod ρ B := by
      apply VectorMeasure.prod_eq_of_forall_apply_prod
      intro S U hS hU
      simp only [B, add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', add_mul]
    simp only [h, VectorMeasure.map_add]
  · intro c μ
    have h : (c • μ).prod ρ B = c • (μ.prod ρ B) := by
      apply VectorMeasure.prod_eq_of_forall_apply_prod
      intro S U hS hU
      simp only [B, smul_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply',
        smul_eq_mul, mul_assoc]
    simp only [h, VectorMeasure.map_smul, RingHom.id_apply]

theorem referenceUV_torusScalarRightConvolve_apply (L : ℝ) [Fact (0 < L)]
    (ρ μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure ρ.variation] [IsFiniteMeasure μ.variation] :
    referenceUV_torusScalarRightConvolve L ρ μ = referenceUV_torusScalarConvolution L μ ρ := rfl

/-- The operation taking a pinned two-source coefficient to its
smoothed displacement measure is complex linear. -/
@[expose] noncomputable def referenceUV_torusScalarSmoothDisplacement
    (L : ℝ) [Fact (0 < L)] (ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure ρ.variation] :
    VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ →ₗ[ℂ]
      VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
  (referenceUV_torusScalarRightConvolve L ρ).comp (VectorMeasure.mapₗ (referenceUV_torusScalarDisplacement L))

theorem referenceUV_torusScalarSmoothDisplacement_apply
    (L : ℝ) [Fact (0 < L)] (ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure ρ.variation] [IsFiniteMeasure μ.variation] :
    referenceUV_torusScalarSmoothDisplacement L ρ μ =
      referenceUV_torusScalarConvolution L (μ.map (referenceUV_torusScalarDisplacement L)) ρ := rfl

end TiltedIsing.Impl.RG
