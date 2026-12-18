-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolutionAssoc
import Mathlib.Tactic

/-! # Testing the scalar convolution without taking its full variation -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Translates and both orientations of a test on the displacement torus. -/
@[expose] def referenceUV_torusScalarTest (L : ℝ)
    (F : ReferenceUVSquareTorus L → ℂ) (z : ReferenceUVSquareTorus L) (flip : Bool)
    (x : ReferenceUVSquareTorus L) : ℂ :=
  F (z+(if flip then -x else x))

/-- Supremum of the scalar pairing over translations and reflections
of one fixed test. This keeps the free bubble's cancellations. -/
@[expose] noncomputable def referenceUV_torusScalarTestNorm (L : ℝ) [Fact (0 < L)]
    (F : ReferenceUVSquareTorus L → ℂ) (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) : ℝ≥0∞ :=
  ⨆ z : ReferenceUVSquareTorus L, ⨆ flip : Bool,
    ‖∫ᵛ x, referenceUV_torusScalarTest L F z flip x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ

theorem referenceUV_torusScalarTest_measurable (L : ℝ) [Fact (0 < L)]
    (F : ReferenceUVSquareTorus L → ℂ) (hF : Measurable F) (z : ReferenceUVSquareTorus L) (e : Bool) :
    Measurable (referenceUV_torusScalarTest L F z e) := by
  cases e <;> unfold referenceUV_torusScalarTest <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hF.comp (measurable_const.add measurable_id)
  · exact hF.comp (measurable_const.add measurable_neg)

theorem referenceUV_torusScalarTest_pair_le (L : ℝ) [Fact (0 < L)]
    (F : ReferenceUVSquareTorus L → ℂ) (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (z : ReferenceUVSquareTorus L) (e : Bool) :
    ‖∫ᵛ x, referenceUV_torusScalarTest L F z e x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
      referenceUV_torusScalarTestNorm L F μ := by
  let T (z : ReferenceUVSquareTorus L) (e : Bool) :=
    ‖∫ᵛ x, referenceUV_torusScalarTest L F z e x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ
  exact (le_iSup (T z) e).trans (le_iSup (fun z => ⨆ e, T z e) z)

theorem referenceUV_torusScalarTestNorm_le_variation
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (C : ℝ≥0∞)
    (hC : ∀ x, ‖F x‖ₑ ≤ C) (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    referenceUV_torusScalarTestNorm L F μ ≤ C*μ.variation Set.univ := by
  refine iSup_le fun z => iSup_le fun e => ?_
  have h := VectorMeasure.enorm_integral_le_of_enorm_le_const (μ := μ)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := referenceUV_torusScalarTest L F z e)
    (Filter.Eventually.of_forall fun x => hC _)
  simpa only [ContinuousLinearMap.opENorm_mul, mul_one] using h

/-- Reflection of the signed input preserves the same testing budget. -/
theorem referenceUV_torusScalarTestNorm_map_neg_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure μ.variation] :
    referenceUV_torusScalarTestNorm L F (μ.map Neg.neg) ≤ referenceUV_torusScalarTestNorm L F μ := by
  refine iSup_le fun z => iSup_le fun e => ?_
  let f := referenceUV_torusScalarTest L F z e
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hf := referenceUV_torusScalarTest_measurable L F hF.measurable z e
  have hfi : μ.Integrable (f ∘ Neg.neg) :=
    Integrable.of_bound (hf.comp measurable_neg).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _ (Set.mem_univ _))
  rw [VectorMeasure.integral_map measurable_neg hf.aestronglyMeasurable hfi]
  have htest : f ∘ Neg.neg = referenceUV_torusScalarTest L F z (!e) := by
    funext x
    cases e <;> simp [f, referenceUV_torusScalarTest]
  change ‖∫ᵛ x, (f ∘ Neg.neg) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ _
  rw [htest]
  exact referenceUV_torusScalarTest_pair_le L F μ z (!e)

/-- Testing a convolution only needs the shifted-test norm of one
input and the ordinary total variation of the other. -/
theorem referenceUV_torusScalarTestNorm_convolution_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (μ Y : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure Y.variation] :
    referenceUV_torusScalarTestNorm L F (referenceUV_torusScalarConvolution L μ Y) ≤
      referenceUV_torusScalarTestNorm L F μ * Y.variation Set.univ := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  refine iSup_le fun z => iSup_le fun e => ?_
  let f := referenceUV_torusScalarTest L F z e
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hf : Measurable f := referenceUV_torusScalarTest_measurable L F hF.measurable z e
  have hb (x : ReferenceUVSquareTorus L) : ‖f x‖ ≤ K := hK _ (Set.mem_univ _)
  change ‖∫ᵛ x, f x ∂[B; referenceUV_torusScalarConvolution L μ Y]‖ₑ ≤ _
  rw [referenceUV_torusScalarConvolution_comm L μ Y, referenceUV_torusScalarConvolution_pair L Y μ f hf K hb]
  let J (x : ReferenceUVSquareTorus L) := ∫ᵛ y, f (x+y) ∂[B; μ]
  have hJ (x : ReferenceUVSquareTorus L) : ‖J x‖ₑ ≤ referenceUV_torusScalarTestNorm L F μ := by
    let z' := z+(if e then -x else x)
    have htest : (fun y => f (x+y)) = referenceUV_torusScalarTest L F z' e := by
      funext y
      unfold f referenceUV_torusScalarTest z'
      cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_add] <;>
        apply congrArg F <;> abel
    rw [show J x = (∫ᵛ y, referenceUV_torusScalarTest L F z' e y ∂[B; μ]) from by unfold J; rw [htest]]
    exact referenceUV_torusScalarTest_pair_le L F μ z' e
  have h := VectorMeasure.enorm_integral_le_of_enorm_le_const (μ := Y) (B := B) (f := J)
    (Filter.Eventually.of_forall hJ)
  simpa only [B, ContinuousLinearMap.opENorm_mul, mul_one] using h

end TiltedIsing.Impl.RG
