-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVKernelUniqueness
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Passing from separated marked-source tests to a joint potential -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The weighted marginal on marked source positions is determined
by the separated source tests. Equality of the resulting vector
measures then gives the readout for any bounded measurable joint
potential, with collision mass included. -/
theorem referenceUV_pair_markedDensity_of_productTests
    {X Z I : Type*} [MeasurableSpace X] [Fintype I]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (m : Measure (I → Z))
    (F : (I → Z) → ℂ) (hF : Integrable F m)
    (marks : X → I → Z) (hm : Measurable marks)
    (g : X → ℂ) (hg : μ.Integrable g)
    (h : ∀ φ : I → Z → ℝ, (∀ i, Continuous (φ i)) →
      (∀ i t, 0 ≤ φ i t ∧ φ i t ≤ 1) →
      (∫ᵛ x, ((∏ i, φ i (marks x i) : ℝ) : ℂ) * g x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ y, ((∏ i, φ i (y i) : ℝ) : ℂ) * F y ∂m)
    (v : (I → Z) → ℂ) (hv : Measurable v) (K : ℝ) (hK : ∀ y, ‖v y‖ ≤ K) :
    (∫ᵛ x, v (marks x) * g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ y, v y * F y ∂m := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let W := (μ.withDensity g B).map marks
  let D := m.withDensityᵥ F
  haveI : IsFiniteMeasure (μ.withDensity g B).variation :=
    referenceUV_withComplexDensity_finiteVariation μ g hg
  haveI : IsFiniteMeasure W.variation := by unfold W; infer_instance
  haveI : IsFiniteMeasure D.variation := by
    unfold D
    rw [Measure.variation_withDensityᵥ hF]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hF.2
  have hW : W = D := by
    apply referenceUV_kernel_ext_of_productTests
    intro φ hφ hb
    let t (y : I → Z) := ∏ i, φ i (y i)
    let T (y : I → Z) := (t y : ℂ)
    have ht : Measurable t := Finset.measurable_prod _ fun i _ => (hφ i).measurable.comp (measurable_pi_apply i)
    have hT : Measurable T := Complex.continuous_ofReal.measurable.comp ht
    have ht₁ (y : I → Z) : ‖t y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb i _).1)]
      exact Finset.prod_le_one₀ (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)
    have h₁ (y : I → Z) : ‖T y‖ ≤ 1 := by simpa [T] using ht₁ y
    have hI (ν : VectorMeasure (I → Z) ℂ) [IsFiniteMeasure ν.variation] : ν.Integrable t :=
      Integrable.of_bound ht.aestronglyMeasurable 1 (Filter.Eventually.of_forall ht₁)
    change (∫ᵛ y, t y ∂•W) = ∫ᵛ y, t y ∂•D
    rw [← referenceUV_pair_ofReal W t (hI W), ← referenceUV_pair_ofReal D t (hI D)]
    change (∫ᵛ y, T y ∂[B; W]) = ∫ᵛ y, T y ∂[B; D]
    unfold W D
    rw [referenceUV_pair_weightedPushforward μ g hg marks hm T hT 1 h₁,
      referenceUV_pair_withDensityᵥ m F hF T hT 1 h₁]
    exact h φ hφ hb
  calc
    _ = ∫ᵛ y, v y ∂[B; W] := (referenceUV_pair_weightedPushforward μ g hg marks hm v hv K hK).symm
    _ = ∫ᵛ y, v y ∂[B; D] := by rw [hW]
    _ = _ := referenceUV_pair_withDensityᵥ m F hF v hv K hK

/-- The marked marginal transfer commutes with a finite sum of
weighted coefficient measures, such as the sum over outgoing colors. -/
theorem referenceUV_sum_pair_markedDensity_of_productTests
    {X Z I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : A → VectorMeasure X ℂ) [∀ a, IsFiniteMeasure (μ a).variation]
    (m : Measure (I → Z)) (F : (I → Z) → ℂ) (hF : Integrable F m)
    (marks : X → I → Z) (hm : Measurable marks)
    (g : A → X → ℂ) (hg : ∀ a, (μ a).Integrable (g a))
    (h : ∀ φ : I → Z → ℝ, (∀ i, Continuous (φ i)) →
      (∀ i t, 0 ≤ φ i t ∧ φ i t ≤ 1) →
      (∑ a, ∫ᵛ x, ((∏ i, φ i (marks x i) : ℝ) : ℂ) * g a x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ a]) =
      ∫ y, ((∏ i, φ i (y i) : ℝ) : ℂ) * F y ∂m)
    (v : (I → Z) → ℂ) (hv : Measurable v) (K : ℝ) (hK : ∀ y, ‖v y‖ ≤ K) :
    (∑ a, ∫ᵛ x, v (marks x) * g a x ∂[ContinuousLinearMap.mul ℝ ℂ; μ a]) =
      ∫ y, v y * F y ∂m := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let W (a : A) := (μ a).withDensity (g a) B
  let τ := ∑ a, W a
  haveI (a : A) : IsFiniteMeasure (W a).variation :=
    referenceUV_withComplexDensity_finiteVariation (μ a) (g a) (hg a)
  haveI : IsFiniteMeasure τ.variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ W)
  have hpair (f : (I → Z) → ℂ) (hf : Measurable f) (c : ℝ) (hc : ∀ t, ‖f t‖ ≤ c) :
      (∫ᵛ x, f (marks x) ∂[B; τ]) = ∑ a, ∫ᵛ x, f (marks x) * g a x ∂[B; μ a] := by
    unfold τ
    rw [VectorMeasure.integral_finsetSum_vectorMeasure]
    · refine Finset.sum_congr rfl fun a _ => ?_
      unfold W
      have h := referenceUV_pair_weightedPushforward (μ a) (g a) (hg a) id measurable_id
        (f ∘ marks) (hf.comp hm) c (fun x => hc (marks x))
      rwa [VectorMeasure.map_id] at h
    · intro a _
      exact Integrable.of_bound (hf.comp hm).aestronglyMeasurable c
        (Filter.Eventually.of_forall fun x => hc (marks x))
  have hτ :=
    referenceUV_pair_markedDensity_of_productTests τ m F hF marks hm
      (fun _ => (1 : ℂ)) (integrable_const _) (fun φ hφ hb => ?_) v hv K hK
  · refine (hpair v hv K hK).symm.trans ?_
    simpa only [mul_one] using hτ
  · let f (z : I → Z) := ((∏ i, φ i (z i) : ℝ) : ℂ)
    have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_prod _ fun i _ => (hφ i).measurable.comp (measurable_pi_apply i))
    have hb' (z : I → Z) : ‖f z‖ ≤ 1 := by
      rw [show f z = ((∏ i, φ i (z i) : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb i _).1)]
      exact Finset.prod_le_one₀ (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)
    simp only [mul_one]
    exact (hpair f hf 1 hb').trans (h φ hφ hb)

end TiltedIsing.Impl.RG
