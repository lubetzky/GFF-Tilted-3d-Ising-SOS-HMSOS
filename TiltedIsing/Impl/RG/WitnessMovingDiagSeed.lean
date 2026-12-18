-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagLeaves
import Mathlib.Tactic

/-! # The signed seed on the diagonal slices (no leaf premises)

Both ultraviolet leaves are proved (`packet6SampledUVScalarOnM`, `packet6SampledUVReadoutAllE`); the
seed assembly of `WitnessMovingDiagLeaves.lean` therefore holds with no premise beyond the
marked family `m` and `0 < F.shapeConstant`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

theorem packet6MovingMarkedSeedOn_of_diagonalLeaves
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant)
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
    (∀ (B : LastModeSampledFrameCalculus F.shapeConstant), B.flow.κ ≤ κCap →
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
      Packet6MovingMarkedSeedOn F.slice F.shapeConstant K E s cutOf B MP uvRate amplitude 1
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M)) :=
  packet6MovingMarkedSeedOn_of_uvLeavesM F hHpos hexistence hparity K hK activity extExponent extBound
    hExtBound m (packet6SampledUVScalarOnM F hHpos m hexistence hparity K hK activity)
    (packet6SampledUVReadoutAllE F hHpos hexistence hparity K activity)

end

end TiltedIsing.Impl.RG.Weak51

