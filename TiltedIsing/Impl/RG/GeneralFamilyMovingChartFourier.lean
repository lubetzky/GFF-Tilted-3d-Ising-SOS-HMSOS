-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import Mathlib.Tactic

/-! # Uniform covariance bounds from a common momentum estimate

The Fourier and Gram arguments use a common rescaled support ball.
The multiplier is the correction on the actual moving chart.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open MeasureTheory
open scoped ContDiff FourierTransform

/-- A common inverse-chart bound and common rescaled jets imply the fixed
correction's uniform pointwise bounds at every derivative order. -/
theorem movingNativeCorrection_pointwise_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (R A B : ℝ) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, adaptedRescaledSupportRadius (O i) ≤ R)
    (hjets : ∀ i w, ShellRescaledGevreyJets (movingNativeCorrectionSymbol (O i) w)
      (infraredScale (O i).shell 0) A B)
    (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i w x,
      let s := infraredScale (O i).shell 0
      ‖shellMultiPartial (shellInverseFourierInterpolation (movingNativeCorrectionSymbol (O i) w))
        (a,b) x‖ ≤ C * s ^ (1 + (a+b)) * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C,c,hC,hc,hdec⟩ := shellRescaled_momentumPower_uniform_fourier_decay R A B hR hA hB a b
  refine ⟨((2 * Real.pi)^2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro i w x s
  let g := movingNativeCorrectionSymbol (O i) w
  have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
  obtain ⟨hg, hsup⟩ := movingNativeCorrection_regular (O i) w
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus (O i) 0 hsup
  have hr := (shellRescaledMultiplier_support_ball (O i) 0 hsup).trans
    (Metric.closedBall_subset_closedBall (hinv i))
  have hf := hdec _ (shellRescaledMultiplier_contDiff hg s) hr (hjets i w)
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg hcompact s hs a b x]
  exact infrared_scaledInverse_bound hC hc hf s hs (1 + (a + b)) x

/-- A common inverse-chart bound and common jets give one line and Gram
budget for the moving correction at its outer integration scale. -/
theorem movingNativeCorrection_treeShellControl_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (I S A B : ℝ) (hI : 0 < I) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, infraredScale (O i).shell 0 ≤ S)
    (hjets : ∀ i w, ShellRescaledGevreyJets (movingNativeCorrectionSymbol (O i) w)
      (infraredScale (O i).shell 0) A B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ ∀ i,
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (O i) (movingNativeCorrectionSymbol (O i))) κ
        (infraredScale (O i).shell 0) c₁ cΓ) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, h⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A B hI hS hA hB
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun i => ?_⟩
  exact h (O i) 0 (movingNativeCorrectionSymbol (O i)) (hinv i) (hscale i)
    (fun w => (movingNativeCorrection_regular (O i) w).1)
    (fun w => (movingNativeCorrection_regular (O i) w).2) (hjets i)

end TiltedIsing.Impl.RG.Weak51

