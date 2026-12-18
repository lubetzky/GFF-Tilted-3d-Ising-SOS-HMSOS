-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Height.LogKernelSpatial
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open MeasureTheory Filter
open scoped Topology
open TiltedIsing.Impl.Height

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def normalizationSpatialKernel (L : Plane ≃ₗ[ℝ] Plane)
    (x y : Plane) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖

private theorem normalization_spatial_measurable (L : Plane ≃ₗ[ℝ] Plane)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable (fun q : Plane × Plane => f q.1 * g q.2 * normalizationSpatialKernel L q.1 q.2) := by
  have hL : Continuous (fun x => L x) := L.toContinuousLinearEquiv.continuous
  exact ((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
    (measurable_const.mul (Real.measurable_log.comp
      (((hL.comp continuous_fst).sub (hL.comp continuous_snd)).norm.measurable)))

/-- Bounded integrable envelopes with one absolute moment control the spatial pairing. -/
private theorem normalization_spatial_integrable (L : Plane ≃ₗ[ℝ] Plane)
    {B C : Plane → ℝ} (hB : Continuous B) (hC : Continuous C)
    (hBn : ∀ x, 0 ≤ B x) (hCn : ∀ y, 0 ≤ C y)
    (hb : Integrable B) (hc : Integrable C)
    (hbm : Integrable (fun x => ‖x‖ * B x)) (hcm : Integrable (fun y => ‖y‖ * C y))
    {M : ℝ} (hM : ∀ y, C y ≤ M) :
    Integrable (fun q : Plane × Plane => B q.1 * C q.2 * normalizationSpatialKernel L q.1 q.2)
      (volume.prod volume) := by
  let l : Plane → ℝ := (Metric.ball 0 1).indicator (fun z => Real.log ‖z‖)
  have hl : Integrable l :=
    (logKernel_log_norm_integrableOn_ball zero_lt_one).integrable_indicator measurableSet_ball
  have hL : Continuous (fun x => L x) := L.toContinuousLinearEquiv.continuous
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hlL : Integrable (fun z => l (L z)) := by
    change Integrable (l ∘ L.toLinearMap) _
    apply Integrable.comp_aemeasurable (f := L.toLinearMap) _ hL.measurable.aemeasurable
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    exact hl.smul_measure ENNReal.ofReal_ne_top
  let D := ‖(L.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hloc : Integrable (fun q : Plane × Plane => B q.1 * ‖l (L (q.1 - q.2))‖)
      (volume.prod volume) := by
    have hm := ((MeasurePreserving.id (volume : Measure Plane)).prod
      (Measure.measurePreserving_neg (volume : Measure Plane))).comp
      (measurePreserving_prod_sub (volume : Measure Plane) (volume : Measure Plane))
    simpa [Function.comp_def, neg_sub] using hm.integrable_comp_of_integrable (hb.mul_prod hlL.norm)
  have hfar : Integrable (fun q : Plane × Plane =>
      D * ((‖q.1‖ * B q.1) * C q.2 + B q.1 * (‖q.2‖ * C q.2)))
      (volume.prod volume) := by
    exact ((hbm.mul_prod hc).add (hb.mul_prod hcm)).const_mul D
  have hlog : Integrable (fun q : Plane × Plane => B q.1 * C q.2 * Real.log ‖L q.1 - L q.2‖)
      (volume.prod volume) := by
    apply ((hloc.const_mul M).add hfar).mono'
    · exact (((hB.comp continuous_fst).mul (hC.comp continuous_snd)).measurable.mul
        (Real.measurable_log.comp
          (((hL.comp continuous_fst).sub (hL.comp continuous_snd)).norm.measurable))).aestronglyMeasurable
    · filter_upwards with q
      dsimp only [Pi.add_apply]
      have hM₀ := (hCn 0).trans (hM 0)
      have hloc₀ : 0 ≤ M * (B q.1 * ‖l (L (q.1 - q.2))‖) :=
        mul_nonneg hM₀ (mul_nonneg (hBn _) (norm_nonneg _))
      have hfar₀ : 0 ≤ D * ((‖q.1‖ * B q.1) * C q.2 + B q.1 * (‖q.2‖ * C q.2)) := by
        exact mul_nonneg (norm_nonneg _) (add_nonneg
          (mul_nonneg (mul_nonneg (norm_nonneg _) (hBn _)) (hCn _))
          (mul_nonneg (hBn _) (mul_nonneg (norm_nonneg _) (hCn _))))
      simp only [norm_mul, Real.norm_of_nonneg (hBn q.1), Real.norm_of_nonneg (hCn q.2), ← map_sub]
      by_cases hnear : L (q.1 - q.2) ∈ Metric.ball 0 1
      · have he := Set.indicator_of_mem hnear (fun z : Plane => Real.log ‖z‖)
        change l (L (q.1 - q.2)) = _ at he
        rw [← he]
        calc
          _ ≤ B q.1 * M * ‖l (L (q.1 - q.2))‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM _) (hBn _)) (norm_nonneg _)
          _ ≤ _ := by linarith
      · have hz : 1 ≤ ‖L (q.1 - q.2)‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnear
        have hlogle : ‖Real.log ‖L (q.1 - q.2)‖‖ ≤ D * (‖q.1‖ + ‖q.2‖) := by
          rw [Real.norm_of_nonneg (Real.log_nonneg hz)]
          calc
            _ ≤ ‖L (q.1 - q.2)‖ := Real.log_le_self (norm_nonneg _)
            _ ≤ D * ‖q.1 - q.2‖ := (L.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm _
            _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        calc
          _ ≤ B q.1 * C q.2 * (D * (‖q.1‖ + ‖q.2‖)) :=
            mul_le_mul_of_nonneg_left hlogle (mul_nonneg (hBn _) (hCn _))
          _ = D * ((‖q.1‖ * B q.1) * C q.2 + B q.1 * (‖q.2‖ * C q.2)) := by ring
          _ ≤ _ := le_add_of_nonneg_left hloc₀
  refine (hlog.const_mul (-(2 * Real.pi)⁻¹)).congr (Eventually.of_forall fun q => ?_)
  unfold normalizationSpatialKernel
  ring

private theorem normalization_spatial_bound (L : Plane ≃ₗ[ℝ] Plane)
    {f g B C : Plane → ℝ} (hB : ∀ x, ‖f x‖ ≤ B x) (hC : ∀ y, ‖g y‖ ≤ C y)
    (q : Plane × Plane) :
    ‖f q.1 * g q.2 * normalizationSpatialKernel L q.1 q.2‖ ≤
      ‖B q.1 * C q.2 * normalizationSpatialKernel L q.1 q.2‖ := by
  simp only [norm_mul, Real.norm_of_nonneg ((norm_nonneg _).trans (hB q.1)),
    Real.norm_of_nonneg ((norm_nonneg _).trans (hC q.2))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB _))) (norm_nonneg _)

private theorem normalization_spatial_dominated (L : Plane ≃ₗ[ℝ] Plane)
    {f g B C : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hB : ∀ x, ‖f x‖ ≤ B x) (hC : ∀ y, ‖g y‖ ≤ C y)
    (hBC : Integrable (fun q : Plane × Plane => B q.1 * C q.2 *
      normalizationSpatialKernel L q.1 q.2) (volume.prod volume)) :
    Integrable (fun q : Plane × Plane => f q.1 * g q.2 * normalizationSpatialKernel L q.1 q.2)
      (volume.prod volume) := by
  apply hBC.norm.mono' (normalization_spatial_measurable L hf hg).aestronglyMeasurable
  exact Eventually.of_forall (normalization_spatial_bound L hB hC)

private theorem normalization_spatial_tendsto (s : ℝ) (L : Plane ≃ₗ[ℝ] Plane)
    {F G : ℕ → Plane → ℝ} {f g B C : Plane → ℝ}
    (hF : ∀ n, Continuous (F n)) (hG : ∀ n, Continuous (G n))
    (hf : Continuous f) (hg : Continuous g)
    (hFb : ∀ n x, ‖F n x‖ ≤ B x) (hGb : ∀ n y, ‖G n y‖ ≤ C y)
    (hfb : ∀ x, ‖f x‖ ≤ B x) (hgb : ∀ y, ‖g y‖ ≤ C y)
    (hFl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGl : ∀ y, Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    (hBC : Integrable (fun q : Plane × Plane => B q.1 * C q.2 *
      normalizationSpatialKernel L q.1 q.2) (volume.prod volume)) :
    Tendsto (fun n => gffCovariance s L (F n) (G n)) atTop (𝓝 (gffCovariance s L f g)) := by
  have h := tendsto_integral_of_dominated_convergence
    (fun q : Plane × Plane => ‖B q.1 * C q.2 * normalizationSpatialKernel L q.1 q.2‖)
    (fun n => (normalization_spatial_measurable L (hF n) (hG n)).aestronglyMeasurable)
    hBC.norm
    (fun n => Eventually.of_forall (normalization_spatial_bound L (hFb n) (hGb n)))
    (Eventually.of_forall fun q =>
      ((hFl q.1).mul (hGl q.2)).mul_const (normalizationSpatialKernel L q.1 q.2))
  have hFn (n : ℕ) := integral_prod _ (normalization_spatial_dominated L (hF n) (hG n)
    (hFb n) (hGb n) hBC)
  have hfg := integral_prod _ (normalization_spatial_dominated L hf hg hfb hgb hBC)
  simp_rw [hFn, hfg] at h
  exact h.const_mul (s ^ 2)

end TiltedIsing.V2
