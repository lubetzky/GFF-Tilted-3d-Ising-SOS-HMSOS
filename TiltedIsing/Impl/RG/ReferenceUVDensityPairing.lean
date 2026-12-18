-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Complex tests of projected Bochner densities

The spatial shell readout pairs complex Fourier tests against
coefficient measures obtained by pushing forward a Bochner density.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG

private theorem integral_density_simple {X : Type*} [MeasurableSpace X]
    (m : Measure X) (D : X → ℂ) (hD : Integrable D m) (T : SimpleFunc X ℂ) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ D]) =
      ∫ x, T x * D x ∂m := by
  classical
  let η := m.withDensityᵥ D
  have hv : η.variation = m.withDensity (fun x => ‖D x‖ₑ) :=
    Measure.variation_withDensityᵥ hD
  have : IsFiniteMeasure η.variation := by
    rw [hv]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖D x‖ₑ ∂m) < ⊤ from hD.2)⟩
  have hTD (a : SimpleFunc X ℂ) : Integrable (fun x => a x * D x) m := by
    obtain ⟨K, hK⟩ := (a.finite_range.image (fun z => ‖z‖)).bddAbove
    exact hD.bdd_mul (c := K) a.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => hK (Set.mem_image_of_mem _ (Set.mem_range_self x)))
  change (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; η]) = _
  induction T using SimpleFunc.induction with
  | @const c s hs =>
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    have he : s.piecewise (Function.const X c) (Function.const X 0) =
        s.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he, VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.mul_apply',
      show η s = ∫ x in s, D x ∂m from withDensityᵥ_apply hD hs]
    have hmul : (fun x => s.indicator (fun _ => c) x * D x) =
        s.indicator (fun x => c * D x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hmul, integral_indicator hs, integral_const_mul]
  | @add a b _ ha hb =>
    have he : (fun x => (a + b) x * D x) = fun x => a x * D x + b x * D x := by
      funext x
      simp [SimpleFunc.coe_add, add_mul]
    rw [he, integral_add (hTD a) (hTD b)]
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    rw [VectorMeasure.integral_fun_add (a.integrable_of_isFiniteMeasure (μ := η.variation))
      (b.integrable_of_isFiniteMeasure (μ := η.variation)), ha, hb]

/-- Pull a bounded complex test through a Bochner density, with
the same complex multiplication in the two integrals. -/
theorem referenceUV_pair_withDensityᵥ {X : Type*} [MeasurableSpace X]
    (m : Measure X) (D : X → ℂ) (hD : Integrable D m)
    (T : X → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ x, ‖T x‖ ≤ K) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ D]) =
      ∫ x, T x * D x ∂m := by
  let η := m.withDensityᵥ D
  have : IsFiniteMeasure η.variation := by
    rw [show η.variation = m.withDensity (fun x => ‖D x‖ₑ) from Measure.variation_withDensityᵥ hD]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖D x‖ₑ ∂m) < ⊤ from hD.2)⟩
  let a := SimpleFunc.approxOn T hT (Set.range T ∪ {0}) 0 (by simp)
  have ha (n : ℕ) (x : X) : ‖a n x‖ ≤ K := by
    rcases SimpleFunc.approxOn_mem hT (by simp : (0 : ℂ) ∈ Set.range T ∪ {0}) n x with
      ⟨y, hy⟩ | hz
    · rw [← hy]
      exact hK y
    · rw [Set.mem_singleton_iff.mp hz, norm_zero]
      exact (norm_nonneg (T x)).trans (hK x)
  have hlim (x : X) : Tendsto (fun n => a n x) atTop (𝓝 (T x)) :=
    SimpleFunc.tendsto_approxOn hT (by simp : (0 : ℂ) ∈ Set.range T ∪ {0})
      (subset_closure (Or.inl (Set.mem_range_self x)))
  have hleft : Tendsto (fun n => ∫ᵛ x, a n x ∂[ContinuousLinearMap.mul ℝ ℂ; η]) atTop
      (𝓝 (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; η])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (a n).measurable.aestronglyMeasurable) (integrable_const K)
      (fun n => Eventually.of_forall (ha n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ x, a n x * D x ∂m) atTop
      (𝓝 (∫ x, T x * D x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => K * ‖D x‖)
    · exact fun n => (a n).measurable.aestronglyMeasurable.mul hD.1
    · exact hD.norm.const_mul K
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha n x) (norm_nonneg _)
    · filter_upwards with x
      exact (hlim x).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft
    (hright.congr (fun n => (integral_density_simple m D hD (a n)).symm))

/-- The Bochner-density pairing also holds for a measurable integrable
test. Approximating by simple functions only costs twice the test norm. -/
theorem referenceUV_pair_withDensityᵥ_of_integrable {X : Type*} [MeasurableSpace X]
    (m : Measure X) (D : X → ℂ) (hD : Integrable D m)
    (T : X → ℂ) (hT : Measurable T) (hi : (m.withDensityᵥ D).Integrable T)
    (hTD : Integrable (fun x => T x * D x) m) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ D]) =
      ∫ x, T x * D x ∂m := by
  let η := m.withDensityᵥ D
  have hz : (0 : ℂ) ∈ Set.range T ∪ {0} := by simp
  let a := SimpleFunc.approxOn T hT (Set.range T ∪ {0}) 0 hz
  have ha (n : ℕ) (x : X) : ‖a n x‖ ≤ ‖T x‖ + ‖T x‖ :=
    SimpleFunc.norm_approxOn_zero_le hT hz x n
  have hlim (x : X) : Tendsto (fun n => a n x) atTop (𝓝 (T x)) :=
    SimpleFunc.tendsto_approxOn hT hz (subset_closure (Or.inl (Set.mem_range_self x)))
  have hleft : Tendsto (fun n => ∫ᵛ x, a n x ∂[ContinuousLinearMap.mul ℝ ℂ; η]) atTop
      (𝓝 (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; η])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun x => ‖T x‖ + ‖T x‖)
      (fun n => (a n).measurable.aestronglyMeasurable) (hi.norm.add hi.norm)
      (fun n => Eventually.of_forall (ha n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ x, a n x * D x ∂m) atTop
      (𝓝 (∫ x, T x * D x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖T x * D x‖ + ‖T x * D x‖)
    · exact fun n => (a n).measurable.aestronglyMeasurable.mul hD.1
    · exact hTD.norm.add hTD.norm
    · intro n
      filter_upwards with x
      simp only [norm_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (ha n x) (norm_nonneg _)
    · filter_upwards with x
      exact (hlim x).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft
    (hright.congr (fun n => (integral_density_simple m D hD (a n)).symm))

/-- Applying a second complex density multiplies the original Bochner
density pointwise. This also applies to restrictions on collision sets. -/
theorem referenceUV_withDensityᵥ_mul {X : Type*} [MeasurableSpace X]
    (m : Measure X) (P D : X → ℂ) (hP : Integrable P m) (hD : Measurable D)
    (hi : (m.withDensityᵥ P).Integrable D)
    (hPD : Integrable (fun x => P x * D x) m) :
    (m.withDensityᵥ P).withDensity D (ContinuousLinearMap.mul ℝ ℂ) =
      m.withDensityᵥ (fun x => P x * D x) := by
  classical
  ext E hE
  rw [VectorMeasure.withDensity_apply hi, withDensityᵥ_apply hPD hE,
    ← VectorMeasure.integral_indicator hE]
  let F := E.indicator D
  have hF (x : X) : F x * P x = E.indicator (fun y => P y * D y) x := by
    by_cases hx : x ∈ E <;> simp [F, hx, mul_comm]
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; m.withDensityᵥ P]) = _
  rw [referenceUV_pair_withDensityᵥ_of_integrable _ _ hP F (hD.indicator hE)
    (hi.indicator hE) (by simpa only [hF] using hPD.indicator hE)]
  simp_rw [hF]
  exact integral_indicator hE

/-- A complex test on surviving slots pairs with a projected
density by pullback to the complete occurrence chart. -/
theorem referenceUV_pair_projectedDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (D : X → ℂ) (hD : Integrable D m)
    (keep : X → Y) (hkeep : Measurable keep)
    (T : Y → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; (m.withDensityᵥ D).map keep]) =
      ∫ x, T (keep x) * D x ∂m := by
  let η := m.withDensityᵥ D
  have : IsFiniteMeasure η.variation := by
    rw [show η.variation = m.withDensity (fun x => ‖D x‖ₑ) from Measure.variation_withDensityᵥ hD]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖D x‖ₑ ∂m) < ⊤ from hD.2)⟩
  have hi : η.Integrable (T ∘ keep) :=
    Integrable.of_bound (hT.comp hkeep).aestronglyMeasurable K
      (Eventually.of_forall fun x => hK (keep x))
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; η.map keep]) = _
  rw [VectorMeasure.integral_map hkeep hT.aestronglyMeasurable hi]
  exact referenceUV_pair_withDensityᵥ m D hD (T ∘ keep) (hT.comp hkeep) K (fun x => hK (keep x))

end TiltedIsing.Impl.RG
