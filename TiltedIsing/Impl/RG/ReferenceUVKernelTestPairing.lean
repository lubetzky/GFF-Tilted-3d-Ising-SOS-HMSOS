-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Testing a weighted coefficient pushforward

A product of slot tests can be pulled into a bare position integral.
The formula uses the weighted vector measure directly, so it also
applies to projections that concentrate mass on collision diagonals.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- An integrable complex density defines a vector measure of finite variation. -/
theorem referenceUV_withComplexDensity_finiteVariation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D) :
    IsFiniteMeasure (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).variation := by
  rw [VectorMeasure.variation_withDensity hD (by intro a b; simp [nnnorm_mul]),
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [nnnorm_mul])]
  refine ⟨?_⟩
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hD.2

private theorem integral_withDensity_simple {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (u : SimpleFunc X ℝ) :
    (∫ᵛ x, u x ∂•(μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ))) =
      ∫ᵛ x, (u x • D x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.withDensity D B
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  change (∫ᵛ x, u x ∂•η) = ∫ᵛ x, (u x • D x) ∂[B; μ]
  have hmul (a : SimpleFunc X ℝ) : μ.Integrable (fun x => a x • D x) := by
    obtain ⟨K, hK⟩ := (a.finite_range.image (fun r : ℝ => ‖r‖)).bddAbove
    have hb (x : X) : ‖a x‖ ≤ K :=
      hK (Set.mem_image_of_mem _ (Set.mem_range_self x))
    exact Integrable.bdd_smul (φ := (a : X → ℝ)) hD K
      a.measurable.aestronglyMeasurable (Eventually.of_forall hb)
  induction u using SimpleFunc.induction with
  | @const c s hs =>
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    have hp : s.piecewise (Function.const X c) (Function.const X 0) =
        s.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [hp]
    have hf : (fun x => s.indicator (fun _ => c) x • D x) = s.indicator (fun x => c • D x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hf, VectorMeasure.integral_indicator_const _ hs, VectorMeasure.integral_indicator hs,
      VectorMeasure.integral_fun_smul]
    change c • η s = _
    rw [show η = μ.withDensity D B from rfl, VectorMeasure.withDensity_apply hD]
  | @add u v _ hu hv =>
    have hf : (fun x => (u + v) x • D x) = fun x => u x • D x + v x • D x := by
      funext x
      simp [SimpleFunc.coe_add, add_smul]
    rw [hf, VectorMeasure.integral_fun_add (hmul u) (hmul v)]
    simp only [SimpleFunc.coe_add, Pi.add_apply,
      VectorMeasure.integral_fun_add u.integrable_of_isFiniteMeasure v.integrable_of_isFiniteMeasure, hu, hv]

/-- Pull a bounded measurable real test through a complex density.
The density is only assumed integrable with respect to variation. -/
theorem referenceUV_integral_withDensity {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (g : X → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ x, g x ∂•(μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ))) =
      ∫ᵛ x, (g x • D x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.withDensity D B
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  let u := SimpleFunc.approxOn g hg (Set.range g ∪ {0}) 0 (by simp)
  have hub (n : ℕ) (x : X) : ‖u n x‖ ≤ C := by
    have hu : u n x ∈ Set.range g ∪ {0} := SimpleFunc.approxOn_mem hg (by simp : (0 : ℝ) ∈ Set.range g ∪ {0}) n x
    rcases hu with ⟨y, hy⟩ | hy
    · rw [← hy]
      exact hC y
    · rw [Set.mem_singleton_iff.mp hy, norm_zero]
      exact (norm_nonneg (g x)).trans (hC x)
  have hlim (x : X) : Tendsto (fun n => u n x) atTop (𝓝 (g x)) :=
    SimpleFunc.tendsto_approxOn hg (by simp : (0 : ℝ) ∈ Set.range g ∪ {0})
      (subset_closure (Or.inl (Set.mem_range_self x)))
  have hleft : Tendsto (fun n => ∫ᵛ x, u n x ∂•η) atTop (𝓝 (∫ᵛ x, g x ∂•η)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (u n).measurable.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hub n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ᵛ x, (u n x • D x) ∂[B; μ]) atTop
      (𝓝 (∫ᵛ x, (g x • D x) ∂[B; μ])) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun x => C * ‖D x‖)
    · exact fun n => (u n).measurable.aestronglyMeasurable.smul hD.1
    · exact hD.norm.const_mul C
    · intro n
      filter_upwards [] with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hub n x) (norm_nonneg _)
    · filter_upwards [] with x
      exact (hlim x).smul tendsto_const_nhds
  exact tendsto_nhds_unique hleft (hright.congr fun n => (integral_withDensity_simple μ D hD (u n)).symm)

/-- Testing a projected kernel is integration of the pulled-back
test times the density on the full occurrence configuration. -/
theorem referenceUV_integral_weightedPushforward
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (π : X → Y) (hπ : Measurable π)
    (g : Y → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ y, g y ∂•((μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map π)) =
      ∫ᵛ x, (g (π x) • D x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let η := μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  have hi : η.Integrable (g ∘ π) :=
    (integrable_const C).mono' (hg.comp hπ).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (π x))
  change (∫ᵛ y, g y ∂•(η.map π)) = _
  rw [VectorMeasure.integral_map hπ hg.aestronglyMeasurable hi]
  exact referenceUV_integral_withDensity μ D hD (g ∘ π) (hg.comp hπ) C fun x => hC (π x)

end TiltedIsing.Impl.RG
