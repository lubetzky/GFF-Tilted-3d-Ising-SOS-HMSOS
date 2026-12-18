-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Weighted convolution of finite scalar measures on the reference torus -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The weight on a scalar two-point displacement. -/
@[expose] noncomputable def referenceUV_torusScalarEdgeWeight (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (z : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  ENNReal.ofReal (referenceUV_edgeWeight κ ‖z‖)

theorem referenceUV_torusScalarEdgeWeight_measurable (L : ℝ) [Fact (0 < L)] (κ : ℝ) :
    Measurable (referenceUV_torusScalarEdgeWeight L κ) := by
  unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
  fun_prop

theorem referenceUV_torusScalarEdgeWeight_add_le (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : ReferenceUVSquareTorus L) :
    referenceUV_torusScalarEdgeWeight L κ (a+b) ≤
      referenceUV_torusScalarEdgeWeight L κ a * referenceUV_torusScalarEdgeWeight L κ b := by
  have h₁ : (1+‖a+b‖) ≤ (1+‖a‖)*(1+‖b‖) := by
    nlinarith [norm_add_le a b, norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have h₂ : Real.sqrt ‖a+b‖ ≤ Real.sqrt ‖a‖ + Real.sqrt ‖b‖ := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [norm_add_le a b, Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b),
      mul_nonneg (Real.sqrt_nonneg ‖a‖) (Real.sqrt_nonneg ‖b‖)]
  unfold referenceUV_torusScalarEdgeWeight
  rw [← ENNReal.ofReal_mul (by unfold referenceUV_edgeWeight; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_edgeWeight
  calc
    _ ≤ ((1+‖a‖)*(1+‖b‖))^2 * Real.exp (2*κ*(Real.sqrt ‖a‖+Real.sqrt ‖b‖)) := by gcongr
    _ = _ := by
      rw [show 2*κ*(Real.sqrt ‖a‖ + Real.sqrt ‖b‖) =
        2*κ*Real.sqrt ‖a‖+2*κ*Real.sqrt ‖b‖ by ring, Real.exp_add]
      ring

/-- The convolution is the pushforward of the complex vector product
under addition on the torus. It retains the complete signed measures. -/
@[expose] noncomputable def referenceUV_torusScalarConvolution (L : ℝ) [Fact (0 < L)]
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
  (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (fun z => z.1+z.2)

/-- Young's weighted total-variation bound on the torus, including
singular scalar kernels. -/
theorem referenceUV_torusScalarConvolution_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    let w := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ x, w x ∂(referenceUV_torusScalarConvolution L μ ν).variation) ≤
      (∫⁻ x, w x ∂μ.variation) * ∫⁻ y, w y ∂ν.variation := by
  intro w
  let σ := μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)
  let A (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) := z.1+z.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hw : Measurable w := referenceUV_torusScalarEdgeWeight_measurable L κ
  have hσ : σ.variation ≤ μ.variation.prod ν.variation := by
    simpa only [ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := ν) (B := ContinuousLinearMap.mul ℝ ℂ))
  change (∫⁻ x, w x ∂(σ.map A).variation) ≤ _
  calc
    _ ≤ ∫⁻ x, w x ∂σ.variation.map A :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ z, w (A z) ∂σ.variation := lintegral_map hw hA
    _ ≤ ∫⁻ z, w z.1 * w z.2 ∂(μ.variation.prod ν.variation) := by
      apply lintegral_mono' hσ
      intro z
      exact referenceUV_torusScalarEdgeWeight_add_le L κ hκ z.1 z.2
    _ = _ := lintegral_prod_mul hw.aemeasurable hw.aemeasurable

/-- Torus scalar convolution is finite when both factors are finite. -/
theorem referenceUV_torusScalarConvolution_finiteVariation
    (L : ℝ) [Fact (0 < L)] (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    IsFiniteMeasure (referenceUV_torusScalarConvolution L μ ν).variation := by
  unfold referenceUV_torusScalarConvolution
  infer_instance

/-- Pairing the convolution with a bounded measurable test is
iterated complex vector integration against the two factors. -/
theorem referenceUV_torusScalarConvolution_pair (L : ℝ) [Fact (0 < L)]
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (f : ReferenceUVSquareTorus L → ℂ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ z, ‖f z‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ z, f z ∂[B; referenceUV_torusScalarConvolution L μ ν]) =
      ∫ᵛ x, (∫ᵛ y, f (x+y) ∂[B; ν]) ∂[B; μ] := by
  intro B
  let σ := μ.prod ν B
  let A (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) := z.1+z.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hσ : σ.variation ≤ μ.variation.prod ν.variation := by
    simpa only [B, ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := ν) (B := B))
  have hi : Integrable (f ∘ A) (μ.variation.prod ν.variation) :=
    Integrable.of_bound (hf.comp hA).aestronglyMeasurable K (Filter.Eventually.of_forall (fun z => hK (A z)))
  change (∫ᵛ z, f z ∂[B; σ.map A]) = _
  rw [VectorMeasure.integral_map hA hf.aestronglyMeasurable (hi.mono_measure hσ)]
  apply VectorMeasure.integral_prod hi
  intro a b c
  simp only [B, ContinuousLinearMap.mul_apply']
  ring

/-- The difference of convolutions is a sum with one difference in
each product, before taking any weighted variation. -/
theorem referenceUV_torusScalarConvolution_sub (L : ℝ) [Fact (0 < L)]
    (μ μ' ν ν' : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    [IsFiniteMeasure (μ-μ').variation] [IsFiniteMeasure (ν-ν').variation] :
    referenceUV_torusScalarConvolution L μ ν - referenceUV_torusScalarConvolution L μ' ν' =
      referenceUV_torusScalarConvolution L (μ-μ') ν + referenceUV_torusScalarConvolution L μ' (ν-ν') := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) := z.1+z.2
  have H : μ.prod ν B - μ'.prod ν' B = (μ-μ').prod ν B + μ'.prod (ν-ν') B := by
    apply sub_eq_iff_eq_add.mpr
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro S U hS hU
    simp only [B, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', add_apply, sub_apply]
    ring
  have he := congrArg (VectorMeasure.mapGm A) H
  simp only [map_sub, map_add] at he
  change (VectorMeasure.mapGm A) (μ.prod ν B) - (VectorMeasure.mapGm A) (μ'.prod ν' B) =
    (VectorMeasure.mapGm A) ((μ-μ').prod ν B) + (VectorMeasure.mapGm A) (μ'.prod (ν-ν') B)
  exact he

end TiltedIsing.Impl.RG
