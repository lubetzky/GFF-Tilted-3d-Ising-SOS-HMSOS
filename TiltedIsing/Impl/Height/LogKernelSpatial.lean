-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.LogKernelFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of the spatial logarithmic kernel

Local integrability and compact-test estimates for the heat-kernel proof of
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]).
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Height

/-- A radial inverse-distance bound for the logarithm on a bounded ball. -/
theorem logKernel_log_norm_bound {R : ℝ} (hR : 0 < R) (z : LogKernelPlane)
    (hzR : ‖z‖ ≤ R) :
    |Real.log ‖z‖| ≤ (R ^ 2 + 1) * ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  apply abs_le.mpr
  constructor
  · have hb := Real.neg_inv_le_log (norm_nonneg z)
    have hi : ‖z‖⁻¹ ≤ (R ^ 2 + 1) * ‖z‖⁻¹ := by
      have hn : 0 ≤ R ^ 2 * ‖z‖⁻¹ := by positivity
      nlinarith
    linarith
  · apply (Real.log_le_self (norm_nonneg z)).trans
    apply (le_mul_inv_iff₀ hr).mpr
    nlinarith [sq_nonneg (R - ‖z‖)]

/-- The two-dimensional logarithmic singularity is integrable on each bounded ball. -/
theorem logKernel_log_norm_integrableOn_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : LogKernelPlane => Real.log ‖z‖) (Metric.ball 0 R) := by
  apply integrableOn_ball_of_norm_le_rpow (C := R ^ 2 + 1) (α := 1)
    (by simp [LogKernelPlane]) (by simp [LogKernelPlane])
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simp only [Real.norm_eq_abs, Real.rpow_neg_one]
    apply logKernel_log_norm_bound hR z
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  · exact (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable

/-- The logarithmic kernel is locally integrable on the physical plane. -/
theorem logKernel_log_norm_locallyIntegrable :
    LocallyIntegrable (fun z : LogKernelPlane => Real.log ‖z‖) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_lt
  apply (logKernel_log_norm_integrableOn_ball hR).mono_set
  intro x hx
  simpa only [Metric.mem_ball, dist_zero_right] using hKR x hx

/-- Pairing the logarithm of a difference against continuous compact tests is absolutely
integrable on the product plane. -/
theorem logKernel_spatial_product_integrable (f g : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun q : LogKernelPlane × LogKernelPlane =>
      f q.1 * g q.2 * Real.log ‖q.1 - q.2‖) (volume.prod volume) := by
  obtain ⟨R, hR, hfR⟩ := hfc.isCompact.isBounded.exists_pos_norm_lt
  obtain ⟨S, hS, hgS⟩ := hgc.isCompact.isBounded.exists_pos_norm_lt
  let B : Set LogKernelPlane := Metric.closedBall 0 (R + S)
  let l : LogKernelPlane → ℝ := B.indicator (fun z => Real.log ‖z‖)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hl : Integrable l :=
    (logKernel_log_norm_locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall 0 (R + S))).integrable_indicator hB
  obtain ⟨C, hC⟩ := hgc.isCompact.bddAbove_image hg.norm.continuousOn
  have hbound (y : LogKernelPlane) : ‖g y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport g
    · exact (hC (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact le_max_right _ _
  have hbase : Integrable (fun q : LogKernelPlane × LogKernelPlane =>
      ‖f q.1‖ * ‖l (q.1 - q.2)‖) (volume.prod volume) := by
    have hh := ((hf.integrable_of_hasCompactSupport (μ := volume) hfc).norm.mul_prod hl.norm)
    have hm := ((MeasurePreserving.id (volume : Measure LogKernelPlane)).prod
      (Measure.measurePreserving_neg (volume : Measure LogKernelPlane))).comp
      (measurePreserving_prod_sub (volume : Measure LogKernelPlane)
        (volume : Measure LogKernelPlane))
    have hh' := hm.integrable_comp_of_integrable hh
    simpa [Function.comp_def, neg_sub] using hh'
  apply (hbase.const_mul (max C 0)).mono'
  · exact (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).measurable.mul
      (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with q
    by_cases hfx : f q.1 = 0
    · simp [hfx]
    by_cases hgy : g q.2 = 0
    · simp only [hgy, mul_zero, zero_mul, norm_zero]
      positivity
    have hx : ‖q.1‖ < R := hfR _ (subset_tsupport f (by simpa using hfx))
    have hy : ‖q.2‖ < S := hgS _ (subset_tsupport g (by simpa using hgy))
    have hd : q.1 - q.2 ∈ B := by
      change dist (q.1 - q.2) 0 ≤ R + S
      rw [dist_zero_right]
      exact (norm_sub_le _ _).trans (by linarith)
    have hlq : l (q.1 - q.2) = Real.log ‖q.1 - q.2‖ := Set.indicator_of_mem hd _
    rw [norm_mul, norm_mul, ← hlq]
    calc
      ‖f q.1‖ * ‖g q.2‖ * ‖l (q.1 - q.2)‖ ≤
          ‖f q.1‖ * max C 0 * ‖l (q.1 - q.2)‖ := by gcongr; exact hbound _
      _ = _ := by ring

end TiltedIsing.Impl.Height

end
