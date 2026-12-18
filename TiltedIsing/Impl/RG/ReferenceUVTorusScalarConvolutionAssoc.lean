-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolution
import Mathlib.Tactic

/-! # Regrouping scalar convolutions before taking variation -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

private theorem indicator_pair
    {G : Type*} [MeasurableSpace G] (S : Set G) (hS : MeasurableSet S)
    (μ : VectorMeasure G ℂ) [IsFiniteMeasure μ.variation] :
    (∫ᵛ z, S.indicator (fun _ => (1 : ℂ)) z ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = μ S := by
  rw [VectorMeasure.integral_indicator_const _ hS, ContinuousLinearMap.mul_apply', one_mul]

private theorem indicator_one_bound {G : Type*} (S : Set G) (z : G) :
    ‖S.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  by_cases h : z ∈ S <;> simp [h]

/-- Scalar convolution is associative for the actual signed measures,
so a common smoothing factor may be grouped with either input. -/
theorem referenceUV_torusScalarConvolution_assoc (L : ℝ) [Fact (0 < L)]
    (μ ν ξ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] [IsFiniteMeasure ξ.variation] :
    letI := referenceUV_torusScalarConvolution_finiteVariation L μ ν
    letI := referenceUV_torusScalarConvolution_finiteVariation L ν ξ
    referenceUV_torusScalarConvolution L (referenceUV_torusScalarConvolution L μ ν) ξ =
      referenceUV_torusScalarConvolution L μ (referenceUV_torusScalarConvolution L ν ξ) := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let M := referenceUV_torusScalarConvolution L μ ν
  let N := referenceUV_torusScalarConvolution L ν ξ
  haveI : IsFiniteMeasure M.variation := referenceUV_torusScalarConvolution_finiteVariation L μ ν
  haveI : IsFiniteMeasure N.variation := referenceUV_torusScalarConvolution_finiteVariation L ν ξ
  change referenceUV_torusScalarConvolution L M ξ = referenceUV_torusScalarConvolution L μ N
  ext S hS
  let F : G → ℂ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hb : ∀ z, ‖F z‖ ≤ 1 := indicator_one_bound S
  haveI : IsFiniteMeasure (referenceUV_torusScalarConvolution L M ξ).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L M ξ
  haveI : IsFiniteMeasure (referenceUV_torusScalarConvolution L μ N).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L μ N
  have he₁ := referenceUV_torusScalarConvolution_pair L M ξ F hF 1 hb
  have he₂ := referenceUV_torusScalarConvolution_pair L μ N F hF 1 hb
  rw [← indicator_pair S hS, ← indicator_pair S hS]
  change (∫ᵛ z, F z ∂[B; referenceUV_torusScalarConvolution L M ξ]) =
    ∫ᵛ z, F z ∂[B; referenceUV_torusScalarConvolution L μ N]
  rw [he₁, he₂]
  let H (x : G) := ∫ᵛ y, F (x+y) ∂[B; ξ]
  have hJ : Measurable (fun z : G × G => F (z.1+z.2)) :=
    hF.comp (measurable_fst.add measurable_snd)
  have hm : Measurable H :=
    (hJ.stronglyMeasurable.integral_vectorMeasure_prod_right' (B := B) (ν := ξ)).measurable
  have hH (x : G) : ‖H x‖ ≤ 1 * ‖B‖ * ξ.variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun y => hb (x+y)))
  change (∫ᵛ x, H x ∂[B; M]) = _
  rw [referenceUV_torusScalarConvolution_pair L μ ν H hm _ hH]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  have hp := referenceUV_torusScalarConvolution_pair L ν ξ (fun y => F (x+y))
    (hF.comp (measurable_const.add measurable_id)) 1 (fun y => hb (x+y))
  change (∫ᵛ y, H (x+y) ∂[B; ν]) = ∫ᵛ y, F (x+y) ∂[B; N]
  rw [hp]
  simp only [H, add_assoc, B] <;> rfl

/-- Scalar convolution commutes on the additive torus. -/
theorem referenceUV_torusScalarConvolution_comm (L : ℝ) [Fact (0 < L)]
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_torusScalarConvolution L μ ν = referenceUV_torusScalarConvolution L ν μ := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (x : G × G) := x.1+x.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hB : B.flip = B := by
    ext a b
    exact mul_comm b a
  have H := VectorMeasure.map_prod_swap (μ := μ) (ν := ν) (B := B)
  rw [hB] at H
  change (μ.prod ν B).map A = (ν.prod μ B).map A
  rw [← H]
  ext S hS
  rw [VectorMeasure.map_apply _ hA hS, VectorMeasure.map_apply _ hA hS,
    VectorMeasure.map_apply _ measurable_swap (hA hS)]
  congr 1
  ext p
  simp only [mem_preimage, Prod.swap, A, add_comm p.2 p.1]

end TiltedIsing.Impl.RG
