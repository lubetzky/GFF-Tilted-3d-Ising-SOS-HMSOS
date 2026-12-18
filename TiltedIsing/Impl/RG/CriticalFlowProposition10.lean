-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPrintedAdapterRevised
public import TiltedIsing.Impl.RG.CriticalFlowSelectedQuarticBound
import TiltedIsing.Impl.Reference.GMT17PrintedComparison

/-! # On the printed Proposition 10 trajectory -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

local instance packetFourPrintedOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The base-chart gate supplies the common localization comparison
needed to use GMT17 Proposition 10 on the native charts
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_trajectoryComparison_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    PhysicalPacketFourTrajectoryComparison support := by
  obtain ⟨S, hS, hLocalization⟩ := physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  exact physicalPacketFour_trajectoryComparison_of_printedLocalizationV2
    support hsupport S hS hLocalization hPrinted

/-- Under the honeycomb-parity, weighted-bulk, free-liquid and GMT17 inputs, the Brouwer-selected member
has equal original and sampled actions at every depth. The limiting
quartic bound is on the same history (fixed-dispersion and
matched-bulk-flow theorems). -/
theorem physicalPacketFour_selectedOriginalComparisonWithQuarticBound_of_externalInputs_and_proposition10
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) :
    ∃ support > 0,
    ∀ cap : ℝ, 0 < cap →
    ∃ (ε : ConditionalRGDegreeParameter) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (a : {x : ℝ // 0 < x}) (B q : ℝ),
      s.val ≤ cap ∧ 0 < B ∧ 0 < q ∧ ∃ M e A₄ Bₓ C₄ : ℝ, 0 < M ∧ 0 < e ∧ 0 < A₄ ∧ 0 < Bₓ ∧ 0 < C₄ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ hβ : β ∈ D.betaRange, ∀ t : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ t.val
            (coefficientRgSlopeMemSlice F.range t.property β))
          let c : {u : ℝ // 0 < u} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
          let d := coefficientRgMovingScale B q β
          ∀ (i : W.weights) (sites : ℕ ≃ HexCoord), ∃ (y : DressedSourceParameter s.val b)
            (hMark : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
              (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d) (x : SourceCriticalCoordinates),
            let O := P.O i y
            let A := movingNativeChart O
            let G := physicalNativeShellChart A
            let V := physicalNativeUVBulkKernel O
              (physicalT2OuterInput Q P i y sites a c (hMark.trans_lt ENNReal.ofReal_lt_top))
            let C := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
            let H := sourceCriticalHistoryOfCoordinates C.quartic.re x
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
            let z := criticalComplexScalarHistory G (fun j => (H.lambda j : ℂ))
            |C.quartic.re| ≤ A₄*d ∧ ‖x.2.2‖ ≤ Bₓ*d ∧
            |criticalHistoryQuarticLimit C.quartic.re x.2.2| ≤ C₄*d ∧
            physicalChartParameterNorm y.val ≤ M*d ∧ V.PhysicalReal ∧ SourceCriticalHistoryReal H ∧
            SourceCriticalForwardStep (sourceSampledCausalCriticalBeta G V) H ∧
            C = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
            (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
            (∀ j, 0 < R.Z j) ∧
            ∀ j, Quotient.mk (sourceRGActionSetoid G j) (PhysicalT2BulkHistory.normalized A V j) =
              coefficientRgSampledIntegratedAction G
                (criticalCausalShells (criticalHalfCutoff G)
                  (criticalMatchingShell (criticalHalfCutoff G) (adaptedInfraredCutoff G 0) false)
                  R.z R.Z false)
                (criticalOuterHistory (sourceCriticalPrescribedHistory H
                  (fun k => 1 + (R.z (k+1) : ℂ)))) V j := by
  obtain ⟨support, hSupport, hSelected⟩ :=
    physicalPacketFour_selectedOriginalComparisonWithQuarticBound_of_externalInputs_and_trajectoryComparison
      F hF W hexistence hparity hbulk hBrouwer
  exact ⟨support, hSupport, hSelected
    (physicalPacketFour_trajectoryComparison_of_proposition10 support hSupport hPrinted)⟩

end TiltedIsing.Impl.RG.Packet3
