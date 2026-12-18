-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedExactScale

public import TiltedIsing.Impl.RG.DensitySelectedCalibrationS8
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps

import TiltedIsing.Impl.RG.AtomicResponseWithStoppedMemberReadoutsAndSourceShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonMemberAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStopped
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryLinear
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedCommonRate
import TiltedIsing.Impl.RG.AtomicQuarticFromStoppedFlow

import TiltedIsing.Impl.RG.AtomicCorrectedFromStoppedMarkedRadius
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeCaps

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedResponse
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity

public import TiltedIsing.Impl.RG.C3OrdinaryHistoryMark
public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
import all TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndSourceShell
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
public import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerThresholdOn
import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12On
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import TiltedIsing.Impl.RG.CriticalFlowTunedGeometryExactChart
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import TiltedIsing.Impl.RG.AtomicResponseWithStoppedMemberReadouts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerMemberReadoutsOn
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonWindowBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSelectedWindows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCapsMarkedSeed
public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.RG.StoppedProducerExactRemergeChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMixedScaleProfile
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance atomicHistoryStoppedMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Retain the analytic response of the fixed pick alongside its stopped readout
and the corrected, quartic and uniform matched-flow estimates. -/
private theorem s8Stopped_p188MemberReadoutsWithResponseAndHistory_of_selectedComparison
    {F : Family} (hF : Admissible F) {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hScaleCaps : S8SelectedSourcedPrefixScaleCaps S hL hP pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S)
    (hTrial : (s8SelectionAnalyticSourceShellExtension F W).Result S) (C : JetFlowConstants) (hρ : 2 ≤ C.ρ)
    {I lo ci cg BFlow Buv rate ePoint Kpoint Cp : ℝ}
    (hH : 1 ≤ S.H.val) (hI : 1 ≤ I) (hInv : 16 * S.support.val ≤ I)
    (hlo : 0 < lo) (hcg : 0 < cg) (hBFlow : 0 < BFlow) (hBuv : 0 ≤ Buv) (hRate : 0 < rate)
    (hPreflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (hSampled : S8SelectedStoppedSampledReserveAt S lo I C) (hMatch : S8SelectedCausalMatchExactScale S BFlow)
    (hScalarScale : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    {extBound : ℝ} {hExt : 0 < extBound}
    {hFree : ∀ i : W.weights, pressure.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP pressure hlo
      hExt (zero_lt_one.trans_le C.rho_ge_one) hFree)
    (hNative : S8SelectedNativeComparison S lo I ci cg)
    (hWindows : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites, S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate)
    (hePoint : 0 < ePoint) (hKpoint : C.κ ≤ Kpoint) (hCp : 0 < Cp)
    (hPoint : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d),
      T.support = S.support.val → T.scale = S.s → (∀ j, |T.normalization.z j| ≤ ePoint) →
      ∀ j (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Kpoint (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) :
    ∃ P : P188.Selection F W S.support,
      P.B = S.Cd ∧ P.q = S.cd ∧ P.s = S.s ∧ P.b = S.b ∧
      HEq P.P S.P ∧ P.ε = S.ε ∧ P.a = S.A ∧
      (∃ L : P188.Pos, P188.Along P (fun d T => |T.quarticLimit| ≤ L.val * d)) ∧
      (∃ (a c K : P188.Pos) (r : ℝ≥0), 0 < r ∧
        P188.Along P (fun _ T => P188.Corrected T a c K r)) ∧
      (P188.Along P fun _ T => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
        (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
        T.SourceShellSummabilityByEdgeSet) ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      (P188.Along P fun d T => ‖T.parameter.val‖ ≤ S.Y * d) ∧
      ∃ M K cPlanar : ℝ, 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 50 * Real.sqrt cPlanar ≤ C.ρ ∧
      ∃ (start : ℝ) (hStart : P.start ≤ start),
      ∀ β (hβ : start ≤ β) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
        let T := P188.run P β (hStart.trans hβ) ξ i sites
        (T.IsMatched ∧ ∃ R : Packet10SectorStoppedNativeReadout T,
          PhysicalT3SourceAt (P.cold β (hStart.trans hβ))
            (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
            (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
            R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size S.H.val) ∧
        Packet8SelectedCausalFlowCaps T C BFlow M K cPlanar Cp ∧
        (∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
          flow.UniformBounds BFlow criticalHistoryExponent ∧
          flow.dBeta = coefficientRgMovingScale P.B.val P.q.val β ∧ T.history = flow.flow.history) := by
  obtain ⟨P, KShell, cPlanar, Eseed, Etrim, hB, hq, hs, hb, hPacket, hε, ha,
    hKpos, hPlanar, hEseed, hEtrim, hK, hCalc, hCost, hDegree, hRun⟩ :=
    s8Stopped_exists_p188Selection_of_selectedCausalMatchExactScale hF hG hPreflight C hSampled hBFlow.le hMatch
  obtain ⟨_, _, _, _, _, _, _, hκS, hCρ, _⟩ := hSampled
  have hρS : C.ρ ≤ S.ρ := by
    have hρpos := zero_lt_one.trans_le C.rho_ge_one
    exact (show C.ρ ≤ 2 * C.ρ by linarith only [hρpos]).trans hCρ
  obtain ⟨d₀, MOrd, hd₀, hMOrd, hOrdinary⟩ :=
    Packet8NativeTrajectoryAt.nativePrepared_allOrdinaryCaps_of_coldMatch_and_seedCaps
      C hCalc (S := Eseed) (E := Etrim) hBFlow.le
  have hCold := (firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property).eventually_le_const hd₀
  have hCommon :=
    s8Stopped_commonRateShells_of_selectedBounds S hBFlow.le hePoint C.κ_pos.le hKpoint hPoint
      (c₁ := C.c₁) (cPlanar := cPlanar)
  have hRead :=
    s8Stopped_memberReadout_of_uniformComparisonRows hF S hW hL hP hShort hG hScaleCaps
      hMarked C hκS hρS hρ hH hI hInv hlo hCp hPlanar hCost hDegree hCalc hMOrd.le
      hBuv hRate hBFlow hEtrim.le hcg hPreflight hScalarScale hComparison hNative hWindows
  have hReady := (eventually_ge_atTop P.start).and (hCold.and (hCommon.and hRead))
  obtain ⟨start, hAt⟩ := eventually_atTop.mp hReady
  have hStart := (hAt start le_rfl).1
  have hUniform : P188.Along P fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.UniformBounds BFlow criticalHistoryExponent ∧
          flow.dBeta ≤ d ∧ T.history = flow.flow.history :=
    Eventually.of_forall fun β hStop ξ i sites => by
      obtain ⟨_, _, _, _, _, κ, ρ, flow, _, _, hBounds, hSize, hHistory, _⟩ :=
        hRun β hStop ξ i sites
      exact ⟨κ, ρ, flow, hBounds, by simpa only [hB, hq] using hSize.le, hHistory⟩
  have hQuartic := P188.quarticLimit_along_of_uniformFlowBounds P hBFlow
    (by norm_num [criticalHistoryExponent]) hUniform
  have hSize : P188.Along P fun d T => ‖T.parameter.val‖ ≤ S.Y * d := by
    filter_upwards [] with β
    intro hStop ξ i sites
    simpa only [hB, hq] using (hRun β hStop ξ i sites).1
  obtain ⟨_, _, a, K, r, _, hr, _, hCorrected⟩ :=
    s8Stopped_packet3Estimate_of_positiveMarkedRadius hF hG hMarked P
      hs hb hPacket hε ha hB hq hSize
  have hResponse : P188.Along P fun _ T => ∃ B : HmsosCanonicalAnalyticBulkResponse,
      (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
      (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
      T.SourceShellSummabilityByEdgeSet := by
    dsimp only [s8SelectionAnalyticSourceShellExtension] at hTrial
    rcases hTrial with ⟨hsCap, hDegreeMin, hSpatial⟩
    have hCaps := physicalPacketFive_selectedAnalyticResponse_of_markedRadiusAndSourceShell
      (F := F) (W := W) S.support.val S.floorRate.val S.support.property S.floorRate.property
    obtain ⟨_, _, _, _, hAnalytic⟩ :=
      hCaps.choose_spec.choose_spec.2.2
        S rfl hsCap hDegreeMin hSpatial hMarked BFlow hBFlow
    have hTori : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K, ∀ N : ℕ,
        ∃ U : RGTorusShape, U ∈ (F.D.slice β).tori ∧ N ≤ U.scale := by
      by_cases hKne : F.K.Nonempty
      · exact (Weak51.eventually_exists_torus_ge_scale hF.1 hKne hF.2.2.2).mono
          fun _ hAt _ => hAt
      · exact Eventually.of_forall fun _ ξ => (hKne ⟨ξ.val, ξ.property⟩).elim
    cases P with
    | mk eps s b packet a B q startP cold pick =>
      dsimp only at hB hq hs hb hε ha hPacket
      subst B q s b eps a
      have hp := eq_of_heq hPacket
      subst packet
      filter_upwards [hWindows, hAnalytic, hTori] with β hWindow hAnalytic hTori
      intro h ξ i sites
      let choice := pick β h ξ i sites
      let y := choice.1.val
      let hm := choice.1.property
      let critical := choice.2
      obtain ⟨hy, _, _, _, _, κFlow, ρFlow, flow, _, _, hFlow, hD, hHist, hZ, _⟩ :=
        hRun β h ξ i sites
      obtain ⟨Nwin, hWindowsAt⟩ := hWindow (cold β h)
      have hw : S8MarkedAt (cold β h) ξ i y sites := hm.trans_lt ENNReal.ofReal_lt_top
      obtain ⟨B, _, _, _, hUV, hTerms, hSummability⟩ :=
        hAnalytic (cold β h) ξ i y sites hy hm critical (hWindowsAt ξ i y sites hy hw)
          (hTori ξ Nwin) flow hD.le hHist hZ hFlow
      exact ⟨B, hUV, hTerms, hSummability⟩
  have hPlanarDegree : 50 * Real.sqrt cPlanar ≤ C.ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show cPlanar ≤ lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar from
        le_max_left ..)) (by norm_num)).trans hDegree
  refine ⟨P, hB, hq, hs, hb, hPacket, hε, ha,
    ⟨⟨2 * BFlow, mul_pos (by norm_num) hBFlow⟩, hQuartic⟩, ⟨a, ⟨1, one_pos⟩, K, r, hr, hCorrected⟩, hResponse,
    ⟨BFlow, hBFlow, hUniform⟩, hSize, MOrd, KShell, cPlanar, hMOrd, hKpos, hPlanar, hPlanarDegree, start, hStart, ?_⟩
  cases P with
  | mk eps s b packet a B q startP cold pick =>
    dsimp only at hB hq hs hb hε ha hPacket
    subst B q s b eps a
    have hp := eq_of_heq hPacket
    subst packet
    intro β hβ ξ i sites T
    have hAt := hAt β hβ
    let h := hStart.trans hβ
    obtain ⟨hy, hMatched, hScale, hFinite, hSeed, κFlow, ρFlow, flow, hInitial, hCausal,
      hFlow, hD, hHist, hZ, hTrim, hRatio, hShell⟩ := hRun β h ξ i sites
    obtain ⟨hLine, hPoint⟩ := hAt.2.2.1 T flow rfl hScale hZ hFlow hD.le hK (fun j => (hShell j).1)
    have hs₀ : 0 < infraredScale T.native.shell 0 :=
      div_pos T.native.shell.dStar.property (pow_pos zero_lt_two _)
    have hρpos := zero_lt_one.trans_le C.rho_ge_one
    have hSeed' : T.compensated.normAt (Real.sqrt 2 * C.κ) C.ρ (infraredScale T.native.shell 0) ≤
        ENNReal.ofReal (Eseed * coefficientRgMovingScale S.Cd S.cd β) := calc
      _ ≤ T.compensated.normAt (Real.sqrt 2 * C.κ) (2 * C.ρ) (infraredScale T.native.shell 0) :=
        T.compensated.normAt_le_of_degreeWeight_le hs₀.le hρpos.le (by linarith only [hρpos])
      _ ≤ T.compensated.normAt (2 * C.κ) (2 * C.ρ) (infraredScale T.native.shell 0) :=
        T.compensated.normAt_le_of_spatialWeight_le hs₀.le
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) C.κ_pos.le)
      _ ≤ _ := hSeed
    have hOrd j := hOrdinary T hMatched flow (by norm_num [criticalHistoryExponent])
      hFlow hD.le hAt.2.1 hHist hZ hSeed' hTrim (hShell 0).2.1 (fun k => (hShell k).2.2) j
    let choice := pick β h ξ i sites
    refine ⟨⟨hMatched, ?_⟩, ?_⟩
    · exact hAt.2.2.2 (cold β h) ξ i choice.1.val sites hy choice.1.property choice.2
        hMatched hFinite hRatio hLine hPoint (fun j => (hOrd j).1) (fun j => (hOrd j).2)
        ⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hD.le, hHist, hZ, hTrim⟩
    · have hsUpper (j : ℕ) : infraredScale T.native.shell j ≤ 1 := by
        calc
          _ ≤ infraredScale T.native.shell 0 :=
            Packet8NativeTrajectoryAt.infraredScale_le_of_le T.native.shell (Nat.zero_le j)
          _ = S.s.val / 2 := by rw [T.nativeScale_zero_eq, hScale]
          _ ≤ 1 := by linarith only [hG.scale_le_one]
      exact ⟨⟨⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hD.le, hHist, hZ⟩,
        hsUpper, hRatio, hShell, hLine, hPoint, hOrd⟩,
        ⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hD, hHist⟩⟩

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal NNReal

local notation "receivingCap" => selectedNativeReceivingVacua_of_proposition10

private theorem transferHistoryFlowBounds {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hw : W = W') (hs : support = support') (hp : HEq P P')
    (h : ∃ B : ℝ, 0 < B ∧ P188.Along P (fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) :
    ∃ B : ℝ, 0 < B ∧ P188.Along P' (fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history) := by
  subst W' support'
  cases eq_of_heq hp
  exact h

private theorem transferSelectedMarkedSeed {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hw : W = W') (hs : support = support') (hp : HEq P P') {R : ℝ≥0}
    (h : P188.Along P (fun d T => ∀ ρ : ℝ≥0, ρ ≤ R →
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
        ENNReal.ofReal (d + P.B.val * ρ))) :
    P188.Along P' (fun d T => ∀ ρ : ℝ≥0, ρ ≤ R →
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
        ENNReal.ofReal (d + P'.B.val * ρ)) := by
  subst W' support'
  cases eq_of_heq hp
  exact h

private theorem transferInitialDensityCalibration {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hw : W = W') (hs : support = support') (hp : HEq P P')
    (h : P.InitialDensityCalibration) : P'.InitialDensityCalibration := by
  subst W' support'
  cases eq_of_heq hp
  exact h

/-- The stopped selection retains its marked radius and the uniform
shell-zero density calibration on the same selected trajectory. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndCalibration
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet8AtomicEventuallyOn P (fun A _ => A.trajectory.SourceShellSummabilityByEdgeSet) ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      (∃ R : ℝ≥0, 0 < R ∧ P188.Along P.hRun.selection (fun d T =>
        ∀ ρ : ℝ≥0, ρ ≤ R →
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
            ENNReal.ofReal (d + P.hRun.selection.B.val * ρ))) ∧
      P.hRun.selection.InitialDensityCalibration := by
  obtain ⟨C, hWeights⟩ :=
    packet10_remergeChartOn_of_approvedInputs hP hBulk hL hBrouwer hksw hPrinted F hF
  rcases C with ⟨weights, shape, hShape, hScoped, threshold, hThreshold, pressureChart, sectorSource⟩
  change weights = s8PreparedWeightSet_exactChart F hF at hWeights
  subst weights
  let C : Packet10SectorLawChartInputsOn F :=
    ⟨_, shape, hShape, hScoped, threshold, hThreshold, pressureChart, sectorSource⟩
  have hWeights : C.weights = s8PreparedWeightSet_exactChart F hF := rfl
  let extraScale (support : P188.Pos) (_ : P188.Pos) : P188.Pos :=
    let rem := packet10StoppedP188RemergeScaleCap support hPrinted
    let vac := receivingCap support.val support.property hPrinted
    let hist := packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
      support.val support.property hPrinted
    ⟨min rem.val (min vac.choose hist.choose),
      lt_min rem.property (lt_min vac.choose_spec.1 hist.choose_spec.1)⟩
  have hW : Nonempty C.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    let density : s8ExactChartDensitySet F hF := ⟨s8ReferenceDensity, Set.mem_insert _ _⟩
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(density, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let cutoff : ℝ := 0
  let H : P188.Pos := ⟨max 1 C.shape, zero_lt_one.trans_le (le_max_left ..)⟩
  have hH : 1 ≤ H.val := le_max_left ..
  have hShapeH : F.D.shapeConstant ≤ H.val := C.shape_le.trans (le_max_right ..)
  obtain ⟨S, p, ext, lo, I, ci, cg, BFlow, a, Cflow, n, budget, rate, hlo, hFree, hSizeH,
    _, hRatio, hA, hTrial, hMarked, hMarkedSeed, hG, hShort, hρmax, _, hComparison, hScaleCaps, hScalarScale, hExtra,
    hStopped, hSampled, hI, hInv, _, hcg, hNative, hFlow, hMatch, hLong, hcd, hcdp,
    ⟨e, K, Cp, he, hK, hCp, hPoint⟩, hSection⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCapsAndMarkedSeedAndDegreeFloor F hF C.weights hW
      hL hP hBulk hBrouwer hPrinted (s8SelectionAnalyticSourceShellExtension F C.weights) extraScale H hH hShapeH (fun _ _ => 2)
  obtain ⟨Buv, rateUV, hWindows⟩ :=
    s8Stopped_nativeWindows_of_selectedContracts_and_omissionWithCaps S p n lo hlo hG hStopped
      hFree hcd hcdp hLong hShort budget rate (fun k hk => (hSection k hk).2.2)
      (fun k hk => (hSection k hk).1) (fun k _ hReceive hSite hLongCaps hFamilyMass => by
        obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
            hKroot, hKsize, hAbar, htRoot, hDecay, hBudget, hInputs⟩ :=
          uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile (hF := hF)
            S p k lo hlo hG hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA
        exact ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs
          S k p lo hlo hStopped rate budget Nsite Kroot Ksize Abar tRoot
          hKroot hKsize hAbar htRoot hDecay hBudget hInputs⟩)
  have hWindows' : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : C.weights.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites,
            S8NativeWindowsAt hβ ξ i y sites hw Nwin (max 0 Buv) rateUV.val := by
    filter_upwards [hWindows] with β hWindows
    intro hβ
    obtain ⟨Nwin, hAt⟩ := hWindows hβ
    refine ⟨Nwin, fun ξ i y sites hy hw => ?_⟩
    exact S8NativeWindowsAt.mono_budget (S := S) (Buv := Buv) (le_max_right 0 Buv)
      (hAt ξ i y sites hy hw)
  obtain ⟨P, hB, hq, hs, hb, hPacket, hε, ha, hQuartic, hCorrected, hResponse, hUniform, hSize, _, _, _, _, _, _, _, start, hStart, hRead⟩ :=
    s8Stopped_p188MemberReadoutsWithResponseAndHistory_of_selectedComparison hF S hW hL hP hShort hG hScaleCaps hMarked hTrial
      Cflow ((le_max_left ..).trans hρmax) (hSizeH.symm ▸ hH) hI hInv hlo hcg hFlow (le_max_left ..) rateUV.property
      hStopped.toS8SelectedStoppedPreflightLegacy hSampled hMatch.2 hScalarScale
      hComparison hNative hWindows' he hK hCp hPoint
  obtain ⟨R, hR, hSeed⟩ := hMarkedSeed
  have hSeedAlong : P188.Along P (fun d T =>
      ∀ ρ : ℝ≥0, ρ ≤ R →
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
          ENNReal.ofReal (d + P.B.val * ρ)) := by
    cases P with
    | mk eps scale bound packet space B q startP cold pick =>
      dsimp only at hB hq hs hb hPacket hε ha
      subst B q scale bound eps space
      have hp := eq_of_heq hPacket
      subst packet
      filter_upwards [hSeed] with β hAt
      intro h ξ i sites
      exact hAt (cold β h) ξ i (pick β h ξ i sites).1.val sites
  have hCal : P.InitialDensityCalibration := by
    obtain ⟨a, c, K, Rc, hRc, hCorrectedAt⟩ := hCorrected
    have hRunAt : P188.Along P fun d T =>
        ‖T.parameter.val‖ ≤ S.Y * d ∧ P188.Corrected T a c K Rc ∧
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤ := by
      unfold P188.Along at hSize hCorrectedAt hSeedAlong ⊢
      filter_upwards [hSize, hCorrectedAt, hSeedAlong] with β hSize hCorrectedAt hSeedAt
      intro h ξ i sites
      exact ⟨hSize h ξ i sites, hCorrectedAt h ξ i sites,
        (hSeedAt h ξ i sites R le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
    have hDegree : 2 * S.ρ * Real.sqrt S.s.val ≤ S.markDegree.val := by
      have h := (div_lt_iff₀ (lt_min zero_lt_one S.markDegree.property)).mp
        hNumerical.activities.2.2.2.1
      exact (by simpa only [one_mul] using h.le : _ ≤ min 1 S.markDegree.val).trans (min_le_right ..)
    have hRate : P.q.val ≤ min F.D.c₀ ((3 * p.val / 32) * F.D.c₀) := by
      rw [hq]
      exact le_min hcd hcdp
    exact P.density_zero_close_along_of_s8ReceiverGuards hF hP hL S hs hb hPacket hε ha
      hG hComparison hDegree hRate hRc hR hRunAt
  have hShapeC : C.shape ≤ S.H.val := by rw [hSizeH]; exact le_max_right ..
  obtain ⟨D, hChart, ⟨A, hSupport, hSelection, hScale, hCutoff⟩, _⟩ :=
    packet10_stoppedProducers_of_p188MemberReadoutsOn hF C P sites hStart hShapeC cutoff
      (fun β hβ ξ i => (hRead β hβ ξ i sites).1)
  have hWeight : D.weights = C.weights :=
    (congrArg Packet10SectorLawChartInputsOn.weights hChart).trans
      (show (C.raiseThreshold start).weights = C.weights from rfl)
  have hCap : A.selection.s.val ≤ (extraScale A.support p).val := by
    simpa only [hScale, hs, hSupport] using hExtra
  have hRem : A.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap A.support hPrinted).val :=
    hCap.trans (min_le_left _ _)
  have hVac : A.selection.s.val ≤ (receivingCap A.support.val A.support.property hPrinted).choose :=
    hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  let hist := packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
    A.support.val A.support.property hPrinted
  have hHistoryCap : A.selection.s.val ≤ hist.choose :=
    hCap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUniform' := transferHistoryFlowBounds hWeight.symm hSupport.symm hSelection.symm hUniform
  have hSeedAligned := transferSelectedMarkedSeed hWeight.symm hSupport.symm hSelection.symm hSeedAlong
  obtain ⟨hQuartic, hCorrected, hResponse⟩ :=
    selectedResponseAndSourceShellEstimates_of_heq hWeight.symm hSupport.symm hSelection.symm
      hQuartic hCorrected hResponse
  let P := Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    D A hPrinted (packet10StoppedP188RemergeScaleCap_spec hRem).1
  obtain ⟨hBulkResponse, hSourceShell⟩ := atomicResponseAndSourceShell_of_alignedRun P hResponse
  obtain ⟨B, hB, hFlow⟩ := hUniform'
  exact ⟨P, hWeight.trans hWeights, hCutoff, hRem, hVac, hQuartic, hCorrected,
    hBulkResponse, hSourceShell, hHistoryCap, ⟨B, hB, hFlow⟩,
    hist.choose_spec.2 P rfl hHistoryCap B hB hFlow, ⟨R, hR, hSeedAligned⟩,
    transferInitialDensityCalibration hWeight.symm hSupport.symm hSelection.symm hCal⟩

/-- The history-capped stopped producer with the retained marked seed. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndMarkedSeed
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet8AtomicEventuallyOn P (fun A _ => A.trajectory.SourceShellSummabilityByEdgeSet) ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      (∃ R : ℝ≥0, 0 < R ∧ P188.Along P.hRun.selection (fun d T =>
        ∀ ρ : ℝ≥0, ρ ≤ R →
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
            ENNReal.ofReal (d + P.hRun.selection.B.val * ρ))) := by
  obtain ⟨P, hW, hCutoff, hScale, hVac, hQuartic, hCorrected, hResponse, hShell,
    hHistoryCap, hFlow, hHistory, hSeed, _⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndCalibration hF hL hP hBulk hBrouwer hksw hPrinted
  exact ⟨P, hW, hCutoff, hScale, hVac, hQuartic, hCorrected, hResponse, hShell,
    hHistoryCap, hFlow, hHistory, hSeed⟩

/-- The history-capped producer with the original and outputs. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet8AtomicEventuallyOn P (fun A _ => A.trajectory.SourceShellSummabilityByEdgeSet) ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P := by
  obtain ⟨P, hW, hCutoff, hScale, hVac, hQuartic, hCorrected, hResponse, hShell,
    hHistoryCap, hFlow, hHistory, _⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndMarkedSeed hF hL hP hBulk hBrouwer hksw hPrinted
  exact ⟨P, hW, hCutoff, hScale, hVac, hQuartic, hCorrected, hResponse, hShell,
    hHistoryCap, hFlow, hHistory⟩

end TiltedIsing.Impl.RG.Weak51
