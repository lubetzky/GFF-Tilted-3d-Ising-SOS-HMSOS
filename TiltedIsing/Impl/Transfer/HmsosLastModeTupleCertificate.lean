-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFramePreflight
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeRealized

/-! # Numerical and sampled-member data at the joint tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped Topology

/-- Data at one tuple chosen jointly with fixed-zero tuning.
One compact physical first step covers the eventual native guards at
densities in `Q`. Its cutoff cap controls the exterior pressure costs;
the exact-zero family is fixed at the tuple's `s₀` and `bStar`.
The stopped calculus and its degree ceiling precede the first-step
record, whose spatial and shell bounds allow that same calculus to be used.
The realized sample uses the same first step and matched history.
See Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.42 [`prop:interacting-central-sector`]. -/
@[expose] def HmsosLastModeTupleCertificate
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
  ∀ (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput),
    ∃ (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
      (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
          MP.c extExponent extBound hExtBound B).val extExponent extBound),
      let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
        MP.c extExponent extBound hExtBound B S
      MP.s₀ = S.s ∧ MP.bStar = S.b.val ∧ MP.cd < G.trimRate.val ∧
      G.flow.κ ≤ G.spatialCap.val ∧ B.Supports S.exactZero S.s ∧
      4 * B.degreeCeiling.val * Real.sqrt MP.s₀.val ≤ MP.c.val ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hb : β ∈ ((FH K hK).slice β).betaRange)
          (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (ρ : OpenDensitySimplex), ρ ∈ Q →
        ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ
            (coefficientRgMemSliceParameterRange (FH K hK) hξ β)
            MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P →
          HmsosPreparedSampledDispersionAt S MP hb hξ w P

end TiltedIsing.Impl.Transfer
