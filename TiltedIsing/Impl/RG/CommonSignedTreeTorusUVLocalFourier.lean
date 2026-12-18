-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalJets
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Fourier decay of the compensated UV correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped ContDiff FourierTransform

private theorem localCorrection_support_radius
    (O : AdaptedInfraredCutoffData) (I : ℝ) (hI : 0 < I)
    (hinv : ‖O.A.symm.toContinuousLinearMap‖ ≤ I) {g : ℝ × ℝ → ℂ}
    (hsupp : ∀ q ∈ Function.support g,
      momentumNorm (O.A q) ≤ 2 * infraredScale O.shell 0) :
    let s := infraredScale O.shell 0
    Function.support g ⊆ Metric.closedBall 0 (s * (2*I)) ∧
    Function.support (shellRescaledMultiplier g s) ⊆ Metric.closedBall 0 (2*I) := by
  intro s
  have hs : 0 < s := div_pos (O.shell.dStar.property) (by positivity)
  have hg {q : ℝ × ℝ} (hq : q ∈ Function.support g) : ‖q‖ ≤ s * (2*I) := calc
    ‖q‖ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        O.A.symm.toContinuousLinearMap.le_opNorm (O.A q)
    _ ≤ I * (2*s) := mul_le_mul hinv ((momentumProductNorm_le _).trans (hsupp q hq))
      (norm_nonneg _) hI.le
    _ = _ := by ring
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hg hq
  · have hq' : s • q ∈ Function.support g := by
      apply Function.mem_support.mpr
      intro h
      exact (Function.mem_support.mp hq) (by simp [shellRescaledMultiplier, h])
    have hb := hg hq'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hb
    simpa [Metric.mem_closedBall, dist_zero_right] using le_of_mul_le_mul_left hb hs

/-- Uniform spatial derivative decay at the actual outer scale for the
local correction of either of the first two regulated vacua. The support
argument uses the outer radius of the correction, which is unchanged
when its inner radius is smaller than the usual dyadic annulus. -/
theorem physicalTorusUVLocalCorrection_pointwise_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (P : ι → PhysicalDispersionSetup) (j : Fin 2)
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hreg : ∀ i w,
      ContDiff ℝ ∞ (physicalTorusUVLocalCorrection (P i) (O i) j w) ∧
      ∀ q ∈ Function.support (physicalTorusUVLocalCorrection (P i) (O i) j w),
        momentumNorm ((O i).A q) ≤ 2 * infraredScale (O i).shell 0)
    (hjets : ∀ i w, ShellRescaledGevreyJets (physicalTorusUVLocalCorrection (P i) (O i) j w)
      (infraredScale (O i).shell 0) A B)
    (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i w x,
      let s := infraredScale (O i).shell 0
      ‖shellMultiPartial
        (shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (P i) (O i) j w))
        (a,b) x‖ ≤ C * s ^ (1 + (a+b)) *
          Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C,c,hC,hc,hdec⟩ := shellRescaled_momentumPower_uniform_fourier_decay
    (2*I) A B (by positivity) hA hB a b
  refine ⟨((2 * Real.pi)^2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro i w x s
  let g := physicalTorusUVLocalCorrection (P i) (O i) j w
  have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
  obtain ⟨hg, hsup⟩ := hreg i w
  obtain ⟨hball, hr⟩ := localCorrection_support_radius (O i) I hI (hinv i) hsup
  have hcompact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hball
  have hf := hdec _ (shellRescaledMultiplier_contDiff hg s) hr (hjets i w)
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg hcompact s hs a b x]
  exact infrared_scaledInverse_bound hC hc hf s hs (1 + (a+b)) x

end TiltedIsing.Impl.RG.Packet3

