-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerLiftMeasurable
import Mathlib.Tactic

/-! # Signed planar Taylor sampler averages -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory

/-- The signed planar comparison to a scale-one Peano sampler row. -/
noncomputable def TaylorReplacement.signedPlanarAverage (R : TaylorReplacement)
    (c0 L : ℝ) (x d : ℝ × ℝ) : ℂ :=
  ∫ τ : ℝ in 0..1, R.peanoWeight τ *
    signedTaylorPlanarSampler L (taylorSamplingProfile c0) (x + τ • d)

/-- The torus Peano integrand is continuous and hence interval integrable. -/
theorem TaylorReplacement.intervalIntegrable_torusSampler (R : TaylorReplacement)
    (c0 L : ℝ) (x d : ℝ × ℝ) :
    IntervalIntegrable (fun τ : ℝ => R.peanoWeight τ *
      torusProbeKernel c0 L (taylorSamplingProfile c0) (x + τ • d)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  apply R.continuous_peanoWeight.mul
  have h : Continuous (torusProbeKernel c0 L (taylorSamplingProfile c0)) := by
    unfold torusProbeKernel momentumPairing
    fun_prop
  exact h.comp (continuous_const.add (continuous_id.smul continuous_const))

/-- The difference of torus and signed planar averages is the integral of the
pointwise defect, even across nearest-lift seams. -/
theorem TaylorReplacement.torusAverage_sub_signedPlanarAverage
    (R : TaylorReplacement) (c0 : ℝ) (hc : 0 < c0) (L : ℝ) (x d : ℝ × ℝ) :
    (∫ τ : ℝ in 0..1, R.peanoWeight τ *
      torusProbeKernel c0 L (taylorSamplingProfile c0) (x + τ • d)) -
        R.signedPlanarAverage c0 L x d =
      ∫ τ : ℝ in 0..1, R.peanoWeight τ *
        (torusProbeKernel c0 L (taylorSamplingProfile c0) (x + τ • d) -
          signedTaylorPlanarSampler L (taylorSamplingProfile c0) (x + τ • d)) := by
  unfold TaylorReplacement.signedPlanarAverage
  rw [← intervalIntegral.integral_sub (R.intervalIntegrable_torusSampler c0 L x d)
    (R.intervalIntegrable_signedSampler c0 hc L x d)]
  congr 1
  funext τ
  ring

/-- The signed planar average has the same inverse-square finite-size defect
for either orientation of the segment. -/
theorem TaylorReplacement.norm_torusAverage_sub_signedPlanarAverage_le
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L →
      ∀ (R : TaylorReplacement) (x d : ℝ × ℝ),
      ‖(∫ τ : ℝ in 0..1, R.peanoWeight τ *
        torusProbeKernel c0 L (taylorSamplingProfile c0) (x + τ • d)) -
          R.signedPlanarAverage c0 L x d‖ *
        Real.exp (b * Real.sqrt (quotientRadius L x)) ≤
          (A / L^2) * Real.exp (b * Real.sqrt ‖d‖) := by
  obtain ⟨A, b, hA, hb, h⟩ := norm_taylorSamplingProfile_segmentDefect_weighted_le c0 hc
  refine ⟨A, b, hA, hb, ?_⟩
  intro L hL R x d
  rw [R.torusAverage_sub_signedPlanarAverage c0 hc L x d]
  simpa only [signedTaylorPlanarSampler, one_mul] using
    h hL x d R.peanoWeight (show (0 : ℝ) ≤ 1 by norm_num) R.norm_peanoWeight_le

end TiltedIsing.Impl.Reference.GMT20Parameters
