-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Scalar integration against a complex Bochner density -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

private theorem integral_simple_withDensityVec {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : X → ℂ) (hP : Integrable P μ) (u : SimpleFunc X ℂ) :
    (∫ᵛ x, u x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ P]) =
      ∫ x, u x * P x ∂μ := by
  classical
  let η := μ.withDensityᵥ P
  have : IsFiniteMeasure η.variation := by
    rw [show η = μ.withDensityᵥ P from rfl, Measure.variation_withDensityᵥ hP]
    exact ⟨by simpa using (show ∫⁻ x, ‖P x‖ₑ ∂μ < ⊤ from hP.2)⟩
  have hm (a : SimpleFunc X ℂ) : Integrable (fun x => a x * P x) μ := by
    obtain ⟨C, hC⟩ := (a.finite_range.image (fun z : ℂ => ‖z‖)).bddAbove
    exact hP.bdd_mul (c := C) a.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => hC (mem_image_of_mem _ (mem_range_self x)))
  induction u using SimpleFunc.induction with
  | @const c s hs =>
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    have he : s.piecewise (Function.const X c) (Function.const X 0) =
        s.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    simp only [he]
    have hf : (fun x => s.indicator (fun _ => c) x * P x) =
        s.indicator (fun x => c * P x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hf, VectorMeasure.integral_indicator_const _ hs,
      integral_indicator hs, integral_const_mul]
    change c * (μ.withDensityᵥ P) s = _
    rw [withDensityᵥ_apply hP hs]
  | @add u v _ hu hv =>
    simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
    rw [VectorMeasure.integral_fun_add u.integrable_of_isFiniteMeasure v.integrable_of_isFiniteMeasure,
      integral_add (hm u) (hm v), hu, hv]

/-- Integrating a bounded complex test against a vector measure given by
a Bochner density yields the ordinary integral of the product. -/
theorem referenceDensity_integral_withDensityVec {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : X → ℂ) (hP : Integrable P μ)
    (g : X → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ P]) =
      ∫ x, g x * P x ∂μ := by
  let η := μ.withDensityᵥ P
  have : IsFiniteMeasure η.variation := by
    rw [show η = μ.withDensityᵥ P from rfl, Measure.variation_withDensityᵥ hP]
    exact ⟨by simpa using (show ∫⁻ x, ‖P x‖ₑ ∂μ < ⊤ from hP.2)⟩
  let u := SimpleFunc.approxOn g hg (Set.range g ∪ {0}) 0 (by simp)
  have hub (n : ℕ) (x : X) : ‖u n x‖ ≤ C := by
    have hu : u n x ∈ Set.range g ∪ {0} :=
      SimpleFunc.approxOn_mem hg (by simp : (0 : ℂ) ∈ Set.range g ∪ {0}) n x
    rcases hu with ⟨y, hy⟩ | hy
    · rw [← hy]
      exact hC y
    · rw [Set.mem_singleton_iff.mp hy, norm_zero]
      exact (norm_nonneg (g x)).trans (hC x)
  have hlim (x : X) : Tendsto (fun n => u n x) atTop (𝓝 (g x)) :=
    SimpleFunc.tendsto_approxOn hg (by simp : (0 : ℂ) ∈ Set.range g ∪ {0})
      (subset_closure (Or.inl (Set.mem_range_self x)))
  have hleft : Tendsto
      (fun n => ∫ᵛ x, u n x ∂[ContinuousLinearMap.mul ℝ ℂ; η]) atTop
      (𝓝 (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; η])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (u n).measurable.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hub n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ x, u n x * P x ∂μ) atTop
      (𝓝 (∫ x, g x * P x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖P x‖)
    · exact fun n => (u n).measurable.aestronglyMeasurable.mul hP.1
    · exact hP.norm.const_mul C
    · intro n
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hub n x) (norm_nonneg _)
    · filter_upwards [] with x
      exact (hlim x).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft
    (hright.congr fun n => (integral_simple_withDensityVec μ P hP (u n)).symm)

end TiltedIsing.Impl.RG
