-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.LogKernelSpatial

/-!
# Time integrability of the centered heat kernel

Subtracting a fixed heat kernel removes the large-time constant in the proof of
`thm:gff-limits#log-kernel-gff` (Corollary 5.57 [`cor:height-covariance-limit`]).
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Height

/-- The reciprocal Frullani difference is absolutely integrable on positive times. -/
theorem logKernelFrullani_reciprocal_integrableOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => t⁻¹ * (Real.exp (-a / t) - Real.exp (-b / t))) (Set.Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff' (logKernelFrullaniIntegrand a b)
    (p := -1) (by norm_num)).mpr (logKernelFrullaniIntegrand_integrableOn a b ha hb)
  apply h.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  have htpos : 0 < t := ht
  have hrpow : t ^ ((-1 : ℝ) - 1) = (t ^ (2 : ℝ))⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -2 by norm_num]
    exact Real.rpow_neg htpos.le 2
  rw [hrpow]
  simp only [Real.rpow_neg_one, logKernelFrullaniIntegrand, inv_inv, smul_eq_mul,
    div_eq_mul_inv, neg_mul]
  field_simp [htpos.ne']
  exact congrArg (fun q : ℝ => q *
    (Real.exp (-(a / t)) - Real.exp (-(b / t)))) (Real.rpow_natCast t 2).symm

/-- Centered heat kernels are time integrable away from their spatial singularities. -/
theorem logKernelHeatKernelDifference_integrableOn (z z₀ : LogKernelPlane)
    (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) :
    IntegrableOn (fun t => logKernelHeatKernel t z - logKernelHeatKernel t z₀) (Set.Ioi 0) := by
  have ha : 0 < ‖z‖ ^ 2 / 4 := by exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) (by norm_num)
  have hb : 0 < ‖z₀‖ ^ 2 / 4 := by exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz₀)) (by norm_num)
  have h := (logKernelFrullani_reciprocal_integrableOn ha hb).const_mul (4 * Real.pi)⁻¹
  apply h.congr
  filter_upwards with t
  simp only [logKernelHeatKernel]
  ring

/-- The heat kernel decreases as the spatial radius grows. -/
theorem logKernelHeatKernel_antitone_radius {t : ℝ} (ht : 0 < t)
    {z w : LogKernelPlane} (hzw : ‖z‖ ≤ ‖w‖) :
    logKernelHeatKernel t w ≤ logKernelHeatKernel t z := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (4 * Real.pi)⁻¹)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  apply Real.exp_le_exp.mpr
  have hs : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hzw
  exact div_le_div_of_nonneg_right (by linarith : -(‖w‖ ^ 2 / 4) ≤ -(‖z‖ ^ 2 / 4)) ht.le

/-- The heat-kernel difference has a fixed sign for all positive times, so the norm of its
time integral equals the integral of its norm. -/
theorem logKernelHeatKernelDifference_norm_integral (z z₀ : LogKernelPlane)
    (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) :
    (∫ t in Set.Ioi 0, ‖logKernelHeatKernel t z - logKernelHeatKernel t z₀‖) =
      ‖-(2 * Real.pi)⁻¹ * Real.log (‖z‖ / ‖z₀‖)‖ := by
  rw [← logKernelHeatKernelDifference_integral z z₀ hz hz₀]
  rcases le_total ‖z‖ ‖z₀‖ with hle | hle
  · have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        0 ≤ logKernelHeatKernel t z - logKernelHeatKernel t z₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonneg.mpr (logKernelHeatKernel_antitone_radius ht hle)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae hnonneg)]
    exact integral_congr_ae (hnonneg.mono (fun t ht => Real.norm_of_nonneg ht))
  · have hnonpos : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        logKernelHeatKernel t z - logKernelHeatKernel t z₀ ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonpos.mpr (logKernelHeatKernel_antitone_radius ht hle)
    rw [Real.norm_eq_abs, abs_of_nonpos (integral_nonpos_of_ae hnonpos), ← integral_neg]
    exact integral_congr_ae (hnonpos.mono (fun t ht => Real.norm_of_nonpos ht))

/-- The diagonal is null for planar Lebesgue product measure. -/
theorem logKernel_ae_sub_ne_zero :
    ∀ᵐ q : LogKernelPlane × LogKernelPlane ∂volume.prod volume, q.1 - q.2 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  exact Filter.Eventually.of_forall (fun x => (Measure.ae_ne volume x).mono
    (fun y hy => sub_ne_zero.mpr hy.symm))

/-- Absolute integrability of the centered spatial heat pairing on the product of two
planes and positive time. The norm integral in time reduces to the integrable logarithmic
kernel. -/
theorem logKernel_spatial_heat_integrable (f g : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (z₀ : LogKernelPlane) (hz₀ : ‖z₀‖ = 1) :
    Integrable (fun q : (LogKernelPlane × LogKernelPlane) × ℝ =>
      f q.1.1 * g q.1.2 *
        (logKernelHeatKernel q.2 (q.1.1 - q.1.2) - logKernelHeatKernel q.2 z₀))
      ((volume.prod volume).prod (volume.restrict (Set.Ioi 0))) := by
  have hz₀ne : z₀ ≠ 0 := by intro h; simp [h] at hz₀
  have hm : Measurable (fun q : (LogKernelPlane × LogKernelPlane) × ℝ =>
      f q.1.1 * g q.1.2 *
        (logKernelHeatKernel q.2 (q.1.1 - q.1.2) - logKernelHeatKernel q.2 z₀)) := by
    unfold logKernelHeatKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [logKernel_ae_sub_ne_zero] with q hq
    exact (logKernelHeatKernelDifference_integrableOn (q.1 - q.2) z₀ hq hz₀ne).const_mul _
  · have heq : (fun q : LogKernelPlane × LogKernelPlane =>
        ∫ t in Set.Ioi 0, ‖f q.1 * g q.2 *
          (logKernelHeatKernel t (q.1 - q.2) - logKernelHeatKernel t z₀)‖) =ᵐ[volume.prod volume]
        (fun q => (2 * Real.pi)⁻¹ * ‖f q.1 * g q.2 * Real.log ‖q.1 - q.2‖‖) := by
      filter_upwards [logKernel_ae_sub_ne_zero] with q hq
      simp only [norm_mul, integral_const_mul]
      rw [logKernelHeatKernelDifference_norm_integral (q.1 - q.2) z₀ hq hz₀ne, hz₀, div_one]
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
      ring
    exact ((logKernel_spatial_product_integrable f g hf hg hfc hgc).norm.const_mul
      (2 * Real.pi)⁻¹).congr heq.symm

/-- Integrating the centered heat pairing in time yields the logarithmic pairing. -/
theorem logKernel_spatial_heat_integral (f g : LogKernelPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (z₀ : LogKernelPlane) (hz₀ : ‖z₀‖ = 1) :
    (∫ t in Set.Ioi 0, ∫ q : LogKernelPlane × LogKernelPlane,
      f q.1 * g q.2 *
        (logKernelHeatKernel t (q.1 - q.2) - logKernelHeatKernel t z₀)
        ∂volume.prod volume) =
      ∫ q : LogKernelPlane × LogKernelPlane,
        f q.1 * g q.2 * (-(2 * Real.pi)⁻¹ * Real.log ‖q.1 - q.2‖)
        ∂volume.prod volume := by
  rw [← integral_integral_swap (f := fun q : LogKernelPlane × LogKernelPlane => fun t : ℝ =>
    f q.1 * g q.2 * (logKernelHeatKernel t (q.1 - q.2) - logKernelHeatKernel t z₀))
    (logKernel_spatial_heat_integrable f g hf hg hfc hgc z₀ hz₀)]
  apply integral_congr_ae
  filter_upwards [logKernel_ae_sub_ne_zero] with q hq
  have hz₀ne : z₀ ≠ 0 := by intro h; simp [h] at hz₀
  rw [integral_const_mul, logKernelHeatKernelDifference_integral (q.1 - q.2) z₀ hq hz₀ne,
    hz₀, div_one]

end TiltedIsing.Impl.Height

end
