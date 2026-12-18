-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
public import TiltedIsing.Impl.RG.CorrectGramMomentum
import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
import Mathlib.Tactic

/-! # The bare principal covariance and its exact stencil remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open MeasureTheory Lozenge

/-- The bare fast symbol is integrated in the same normalization as
the complete planar stencil. -/
theorem uvPrincipalBareFast_eq_normalizedInverse
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (x : HexCoord) :
    dressedSourceFastSpatialMatrixElement F z x =
      normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F z)) x := by
  classical
  unfold dressedSourceFastSpatialMatrixElement dressedSourceFastCoefficientIntegrand
    normalizedFourierInverse
  have he : (fun k : ℝ × ℝ =>
      if k ∈ momentumSquare then movingFastCovarianceSymbol (sourceFastSetup F z) k *
        physicalMomentumCharacter x k else 0) =
      physicalMomentumFundamentalSquare.indicator
        (fun k => physicalMomentumCharacter x k * movingFastCovarianceSymbol (sourceFastSetup F z) k) := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · have hf : k ∈ physicalMomentumFundamentalSquare := hk
      simpa only [Set.indicator_of_mem hf, ite_eq_left hk] using
        mul_comm (movingFastCovarianceSymbol (sourceFastSetup F z) k)
          (physicalMomentumCharacter x k)
    · have hf : k ∉ physicalMomentumFundamentalSquare := hk
      simp only [Set.indicator_of_notMem hf, ite_eq_right hk]
  rw [← he, Measure.volume_eq_prod, Complex.real_smul, Complex.ofReal_inv]
  rfl

/-- The bare stencil remainder is the negative moving cutoff,
including at each bare zero of the dispersion. -/
theorem uvPrincipalBareStencilRemainder_eq_neg_cutoff
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (k : ℝ × ℝ) :
    let P := sourceFastSetup F z
    P.mu k * movingFastCovarianceSymbol P k - 1 = -(physicalDispersionCutoff P k : ℂ) := by
  intro P
  rw [movingFirstIntegration_fastCovariance_fullMultiplierIdentity F z k]
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
