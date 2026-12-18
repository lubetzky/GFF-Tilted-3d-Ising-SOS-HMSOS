-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagSeed
import Mathlib.Tactic

/-! # The diagonal seed with no positivity hypothesis on the shape constant

`TemperatureIndexedFamily` has no positivity field for `shapeConstant`: the shape constant enters
only as an upper bound for `rgTorusShapeNorm` and, through the frame, as the number `H` of
`LastModeSampledFrameCalculus H`. Replacing `shapeConstant` by `max 1 shapeConstant` keeps every
slice and every other constant and makes the positivity hypothesis of
`packet6MovingMarkedSeedOn_of_diagonalLeaves` automatic; the seed is then stated for the number
`max 1 F.shapeConstant`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

/-- The same family with the shape bound enlarged to `max 1 shapeConstant`; every slice and every
other constant is unchanged. -/
@[reducible] def packet6FamilyMaxShape {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) : TemperatureIndexedFamily Ξ :=
  { F with
    shapeConstant := max 1 F.shapeConstant
    shapeConstant_bound := fun β hβ => (F.shapeConstant_bound β hβ).trans (le_max_right _ _) }

/-- The marked family of `F` is a marked family of `packet6FamilyMaxShape F` (same slices). -/
@[reducible] def packet6MarkedFamilyMaxShape
    {F : TemperatureIndexedFamily (ℝ × ℝ)} (m : CoefficientRgMarkedEnvelopeFamily F) :
    CoefficientRgMarkedEnvelopeFamily (packet6FamilyMaxShape F) :=
  ⟨m.slice, m.epsilonMarked_tendsto_zero, m.markedRadius_tendsto_top⟩

theorem packet6MovingMarkedSeedOn_of_diagonalLeaves_maxShape
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (m : CoefficientRgMarkedEnvelopeFamily F) :
    ∃ dCommon p extRate : ℝ, 0 < dCommon ∧ 0 < p ∧ 0 < extRate ∧
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (_hscale : ∀ w, (E w).s₀.val = s.val)
    (_hchart : ∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (_hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (_hExtExponent : C₁.externalExponent ≤ extExponent) (_hExtMass : C₁.externalMass ≤ extBound)
    (Cfast rowRadius rowMass : ℝ) (_hCfast : 0 < Cfast) (_hrowRadius : 0 < rowRadius)
    (_hrowMass : 0 < rowMass)
    (_hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (E w).toFast z) k‖ ≤ Cfast)
    (_hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (_hCommon : C₁.scale ≤ dCommon)
    (_hSupport : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale),
    ∃ (trimRate κCap : ℝ),
      0 < trimRate ∧ 0 < κCap ∧
    (∀ κ, LastModeSampledSpatialBudget C₁ p extRate rowRadius s.val κ → κ ≤ κCap) ∧
    (∀ (B : LastModeSampledFrameCalculus (max 1 F.shapeConstant)), B.flow.κ ≤ κCap →
    ∀ (MP : CoefficientRgMatchedFlowParameters), MP.c = activity →
    ∀ (ε : ConditionalRGDegreeParameter), B.vacuum.ρ ≤ ε.val⁻¹ →
    4 / ε.val * Real.sqrt s.val ≤ MP.c.val →
    s.val ≤ 1 → MP.cd < trimRate →
    ∀ (KF : ∀ w : K, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁),
    (∀ w, (KF w).weights = w.val.toLiquidHoneycombWeights) →
    (∀ w z x, (KF w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
    (∀ w z k, (KF w).externalMultiplier z k =
      firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
        (2 * C₁.scale) k) →
    ∃ uvRate amplitude : ℝ, 0 < uvRate ∧ 0 ≤ amplitude ∧
      Packet6MovingMarkedSeedOn F.slice (max 1 F.shapeConstant) K E s cutOf B MP uvRate amplitude 1
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M)) :=
  packet6MovingMarkedSeedOn_of_diagonalLeaves (packet6FamilyMaxShape F) (lt_max_of_lt_left one_pos)
    hexistence hparity K hK activity extExponent extBound hExtBound (packet6MarkedFamilyMaxShape m)

end

end TiltedIsing.Impl.RG.Weak51

