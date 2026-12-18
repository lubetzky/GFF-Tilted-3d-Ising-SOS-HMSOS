-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.ReferenceDensityShellConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Continuous anchor spectrum of the sampling row -/

public section

open MeasureTheory FourierTransform
open scoped FourierTransform InnerProductSpace RealInnerProductSpace ContDiff

namespace TiltedIsing.Impl.RG

private noncomputable def ward_f54Multiplier (d : ℝ)
    (q : ReferenceDensityGreenPlane) : ℂ :=
  jetCircularSamplingCutoff d (referenceDensityPlaneCoords ((2 * Real.pi) • q))

private theorem ward_f54Multiplier_contDiff (d : ℝ) :
    ContDiff ℝ ∞ (ward_f54Multiplier d) := by
  unfold ward_f54Multiplier jetCircularSamplingCutoff
  refine (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp ?_
  exact (referenceDensityPlaneCoords.contDiff.comp (contDiff_id.const_smul (2 * Real.pi))).const_smul d⁻¹

private theorem ward_f54Multiplier_hasCompactSupport (d : ℝ) (hd : 0 < d) :
    HasCompactSupport (ward_f54Multiplier d) := by
  let a := d⁻¹ * (2 * Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ReferenceDensityGreenPlane) (2/a))
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hrad : 2/a < ‖q‖ := by simpa [Metric.mem_closedBall, dist_zero] using hq
  unfold ward_f54Multiplier jetCircularSamplingCutoff
  rw [← map_smul, smul_smul, infraredExternalCutoffProfile_zero]
  · simp
  · change 2 ≤ momentumNorm (referenceDensityPlaneCoords (a • q))
    rw [referenceDensityPlaneCoords_radius, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    linarith [(div_lt_iff₀ ha).mp hrad]

private noncomputable def ward_f54Schwartz (d : ℝ) (hd : 0 < d) :
    SchwartzMap ReferenceDensityGreenPlane ℂ :=
  (ward_f54Multiplier_hasCompactSupport d hd).toSchwartzMap (ward_f54Multiplier_contDiff d)

private theorem ward_f54Schwartz_apply (d : ℝ) (hd : 0 < d) (q : ReferenceDensityGreenPlane) :
    ward_f54Schwartz d hd q = ward_f54Multiplier d q := rfl

private theorem ward_f54Inverse_apply (d : ℝ) (hd : 0 < d) (x : ReferenceDensityGreenPlane) :
    𝓕⁻ (ward_f54Schwartz d hd) x =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff d) (referenceDensityPlaneCoords x) := by
  have hdim : Module.finrank ℝ ReferenceDensityGreenPlane = 2 := by simp [ReferenceDensityGreenPlane]
  let f (q : ReferenceDensityGreenPlane) :=
    jetCircularSamplingCutoff d (referenceDensityPlaneCoords q) *
      Complex.exp (Complex.I * (⟪q, x⟫_ℝ : ℂ))
  have hchange := Measure.integral_comp_smul_of_nonneg
    (volume : Measure ReferenceDensityGreenPlane) f (2 * Real.pi) (hR := by positivity)
  rw [hdim] at hchange
  unfold shellInverseFourierInterpolation
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← Measure.volume_eq_prod ℝ ℝ,
    ← referenceDensityPlaneCoords_volumePreserving.integral_comp
      referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding]
  simp only [referenceDensityPlaneCoords_inner]
  change _ = ((2 * Real.pi) ^ 2)⁻¹ • ∫ q, f q
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards with q
  simp only [ward_f54Schwartz_apply, ward_f54Multiplier, f, real_inner_smul_left,
    smul_eq_mul]
  push_cast
  ring_nf

/-- The continuous anchor retains the full circular spectrum,
including its exact vanishing beyond the sampling support. -/
theorem o4Ward_f54Sampling_anchor_integral_fullSpectrum
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    (∫ z, k z * o4WardSamplingPhase (-q) z) =
      jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) q := by
  intro k
  let d := jetEnlargedSamplingRadius D j
  have hd : 0 < d := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
  let G := ward_f54Schwartz d hd
  let H := 𝓕⁻ G
  let t : ℝ := 2 * Real.pi
  have ht : t ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let q' := t⁻¹ • referenceDensityPlaneCoords.symm q
  have hq : referenceDensityPlaneCoords (t • q') = q := by
    rw [show t • q' = referenceDensityPlaneCoords.symm q by
      simp only [q', smul_smul, mul_inv_cancel₀ ht, one_smul],
      ContinuousLinearEquiv.apply_symm_apply]
  have hF : 𝓕 H q' = jetCircularSamplingCutoff d q := by
    rw [show H = 𝓕⁻ G from rfl, fourier_fourierInv_eq,
      show G q' = ward_f54Multiplier d q' from rfl, ward_f54Multiplier, ← hq]
  have hK (x : ReferenceDensityGreenPlane) : H x = k (referenceDensityPlaneCoords x) := by
    rw [show H x = 𝓕⁻ (ward_f54Schwartz d hd) x from rfl, ward_f54Inverse_apply]
    rw [show k = _ from o4Ward_f54Sampling_kernel_apply D j]
  rw [← hF, SchwartzMap.fourier_coe, Real.fourier_eq',
    ← referenceDensityPlaneCoords_volumePreserving.integral_comp
      referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [hK, smul_eq_mul, mul_comm (Complex.exp _)]
  congr 1
  have hphase : -2 * Real.pi * ⟪x,q'⟫_ℝ =
      momentumPairing (-q) (referenceDensityPlaneCoords x) := by
    have hcoord := referenceDensityPlaneCoords_inner (t • q') x
    rw [hq, real_inner_smul_left, real_inner_comm x q'] at hcoord
    have hneg : momentumPairing (-q) (referenceDensityPlaneCoords x) =
        -momentumPairing q (referenceDensityPlaneCoords x) := by
      simp [momentumPairing, add_comm]
    rw [hneg, hcoord]
    dsimp [t]
    ring
  simp only [o4WardSamplingPhase, hphase, mul_comm Complex.I]

end TiltedIsing.Impl.RG
