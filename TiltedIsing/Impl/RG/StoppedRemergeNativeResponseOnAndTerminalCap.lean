-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedCalibrationS8
public import TiltedIsing.Impl.RG.DensitySelectedSeedCausal

import TiltedIsing.Impl.RG.AtomicResponseWithStoppedMemberReadoutsAndSourceShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonMemberAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStopped
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryLinear
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedCommonRate
import TiltedIsing.Impl.RG.AtomicQuarticFromStoppedFlow

import TiltedIsing.Impl.RG.AtomicCorrectedFromStoppedMarkedRadius
import TiltedIsing.Impl.RG.DensityCorrectedSelectedEnvelope
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps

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

public import TiltedIsing.Impl.RG.SelectedNativeSourceShellProducer
public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn
public import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndHistory
import all TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndHistory
import TiltedIsing.Impl.RG.SchwartzTerminalCompact
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRunningRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRunningPrice

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height
open scoped ENNReal NNReal

local notation "receivingCap" => selectedNativeReceivingVacua_of_proposition10

private theorem transferSelectedSeedCausalFlowCapsWithEnvelope {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hw : W = W') (hs : support = support') (hp : HEq P P')
    {degreeFloor : P188.Pos → P188.Pos → P188.Pos → P188.Pos → ℝ}
    (h : Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope P (degreeFloor support)) :
    Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope P' (degreeFloor support') := by
  subst W' support'
  cases eq_of_heq hp
  exact h

/-- Select one stopped run with the receiving, history and terminal scale
caps. The marked-seed selector also imposes its native scale and degree caps
before choosing the member. Retain the prepared response, support-indexed
shell bounds, marked seed, density calibration and weighted initial defect on this run. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeedAndDegreeFloorAndEnvelope
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (cap : P188.Pos → P188.Pos) (degreeFloor : P188.Pos → P188.Pos → P188.Pos → P188.Pos → ℝ) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope P.hRun.selection (degreeFloor P.hRun.support) ∧
      P.hRun.selection.s.val ≤ (cap P.hRun.support).val := by
  obtain ⟨C, hWeights⟩ :=
    packet10_remergeChartOn_of_approvedInputs hP hBulk hL hBrouwer hksw hPrinted F hF
  rcases C with ⟨weights, shape, hShape, hScoped, threshold, hThreshold, pressureChart, sectorSource⟩
  change weights = s8PreparedWeightSet_exactChart F hF at hWeights
  subst weights
  let C : Packet10SectorLawChartInputsOn F :=
    ⟨_, shape, hShape, hScoped, threshold, hThreshold, pressureChart, sectorSource⟩
  have hWeights : C.weights = s8PreparedWeightSet_exactChart F hF := rfl
  let terminalCap (support : P188.Pos) :=
    packet9TerminalShellAnalyticEventual_on_member_of_proposition10
      support.val support.property hPrinted ε hε hsmall
  let extraScale (support : P188.Pos) (_ : P188.Pos) : P188.Pos :=
    let rem := packet10StoppedP188RemergeScaleCap support hPrinted
    let vac := receivingCap support.val support.property hPrinted
    let hist := packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
      support.val support.property hPrinted
    ⟨min (cap support).val (min rem.val (min vac.choose (min hist.choose (terminalCap support).choose))),
      lt_min (cap support).property
        (lt_min rem.property (lt_min vac.choose_spec.1
          (lt_min hist.choose_spec.1 (terminalCap support).choose_spec.1)))⟩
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
    _, hRatio, hA, hTrial, hMarked, hMarkedSeed, hG, hShort, hDegreeFloor, _, hComparison, hScaleCaps, hScalarScale, hExtra,
    hStopped, hSampled, hI, hInv, _, hcg, hNative, hFlow, hMatch, hLong, hcd, hcdp,
    ⟨e, K, Cp, he, hK, hCp, hPoint⟩, hSection⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCapsAndMarkedSeedAndDegreeFloor F hF C.weights hW
      hL hP hBulk hBrouwer hPrinted (s8SelectionAnalyticSourceShellExtension F C.weights) extraScale H hH hShapeH degreeFloor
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
  obtain ⟨P, hB, hq, hs, hb, hPacket, hε, ha, hQuartic, hCorrected, hResponse, hUniform, hSize,
      MOrd, KOrd, cPlanar, hMOrd, hKOrd, hPlanar, hPlanarDegree, start, hStart, hRead⟩ :=
    s8Stopped_p188MemberReadoutsWithResponseAndHistory_of_selectedComparison hF S hW hL hP hShort hG hScaleCaps hMarked hTrial
      Cflow ((le_max_left ..).trans hDegreeFloor) (hSizeH.symm ▸ hH) hI hInv hlo hcg hFlow (le_max_left ..) rateUV.property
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
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  obtain ⟨η, _, _, hη, _, _, hCompSpace, _, _, _⟩ :=
    hStopped.toS8SelectedStoppedPreflightLegacy.compensated
  have hDiscSpace : 4 * S.κ.val * Real.sqrt S.s.val ≤ S.A.val := by
    linarith only [hη, hCompSpace]
  have hScaledDegree := (div_lt_iff₀ (lt_min zero_lt_one S.markDegree.property)).mp
    hNumerical.activities.2.2.2.1
  have hDegreeReserve : 2 * S.ρ * Real.sqrt S.s.val ≤ min 1 S.markDegree.val := by
    simpa only [one_mul] using hScaledDegree.le
  let MSeed : P188.Pos := ⟨3 * S.Y + 1, by linarith only [S.yNonneg]⟩
  let BSeed : P188.Pos := ⟨1 + P.B.val * R, by positivity [P.B.property]⟩
  have hSeedBudget : P188.Along P fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ MSeed.val * d ∧
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal BSeed.val := by
    have hCold := (firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property).eventually_le_const
      (show (0 : ℝ) < 1 from zero_lt_one)
    unfold P188.Along at hSize hSeedAlong ⊢
    filter_upwards [hSize, hSeedAlong, hCold] with β hSize hSeedAt hd
    intro h ξ i sites
    let T := P188.run P β h ξ i sites
    let d := coefficientRgMovingScale P.B.val P.q.val β
    have hd₀ : 0 ≤ d := by unfold d coefficientRgMovingScale; positivity [P.B.property]
    refine ⟨?_, (hSeedAt h ξ i sites R le_rfl).trans ?_⟩
    · have hParam := (packetFour_chartNorm_le_three_norm T.parameter.val).trans
        (mul_le_mul_of_nonneg_left (hSize h ξ i sites) (by norm_num))
      exact hParam.trans (by dsimp only [MSeed]; nlinarith only [hd₀])
    · exact ENNReal.ofReal_le_ofReal (by
        change d + P.B.val * R ≤ 1 + P.B.val * R
        exact add_le_add_left hd _)
  obtain ⟨Kenvelope, Renvelope, hRenvelope, _, hEnvelope⟩ :=
    s8Stopped_correctedAtDensityWeight_of_selectedGuards hG P hs hb hPacket hε ha hDiscSpace hR hSeedBudget
  have hInitial : P.InitialDensityCalibration ∧ P.InitialSingletonRemainder S.κ.val S.ρ := by
    obtain ⟨a, c, K, Rc, hRc, hCorrectedAt⟩ := hCorrected
    have hRunAt : P188.Along P fun d T =>
        ‖T.parameter.val‖ ≤ S.Y * d ∧ P188.Corrected T a c K Rc ∧
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤ := by
      unfold P188.Along at hSize hCorrectedAt hSeedAlong ⊢
      filter_upwards [hSize, hCorrectedAt, hSeedAlong] with β hSize hCorrectedAt hSeedAt
      intro h ξ i sites
      exact ⟨hSize h ξ i sites, hCorrectedAt h ξ i sites,
        (hSeedAt h ξ i sites R le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
    have hDegree := hDegreeReserve.trans (min_le_right ..)
    have hRate : P.q.val ≤ min F.D.c₀ ((3 * p.val / 32) * F.D.c₀) := by
      rw [hq]
      exact le_min hcd hcdp
    exact ⟨P.density_zero_close_along_of_s8ReceiverGuards hF hP hL S hs hb hPacket hε ha
      hG hComparison hDegree hRate hRc hR hRunAt,
      P.initialSingletonRemainder_along_of_s8ReceiverGuards hF hP hL S hs hb hPacket hε ha
        hG hComparison hDiscSpace hDegree hRate hRc hR hRunAt⟩
  have hShapeC : C.shape ≤ S.H.val := by rw [hSizeH]; exact le_max_right ..
  obtain ⟨D, hChart, ⟨A, hSupport, hSelection, hScale, hCutoff⟩, _⟩ :=
    packet10_stoppedProducers_of_p188MemberReadoutsOn hF C P sites hStart hShapeC cutoff
      (fun β hβ ξ i => (hRead β hβ ξ i sites).1)
  have hWeight : D.weights = C.weights :=
    (congrArg Packet10SectorLawChartInputsOn.weights hChart).trans
      (show (C.raiseThreshold start).weights = C.weights from rfl)
  have hAllCaps : A.selection.s.val ≤ (extraScale A.support p).val := by
    simpa only [hScale, hs, hSupport] using hExtra
  have hNewCap : A.selection.s.val ≤ (cap A.support).val := hAllCaps.trans (min_le_left ..)
  have hCap := hAllCaps.trans (min_le_right ..)
  have hRem : A.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap A.support hPrinted).val :=
    hCap.trans (min_le_left _ _)
  have hVac : A.selection.s.val ≤ (receivingCap A.support.val A.support.property hPrinted).choose :=
    hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  let hist := packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
    A.support.val A.support.property hPrinted
  have hHistoryCap : A.selection.s.val ≤ hist.choose :=
    hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTerminalCap : A.selection.s.val ≤ (terminalCap A.support).choose :=
    hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCausalCaps : Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope P (degreeFloor S.support) := by
    obtain ⟨_, _, _, _, _, _, _, hκS, hρS, _⟩ := hSampled
    have hρ₀ : 0 ≤ Cflow.ρ := zero_le_one.trans Cflow.rho_ge_one
    have hρLimit : Cflow.ρ ≤ S.ρ := le_trans (by linarith only [hρ₀]) hρS
    have hDisc : P188.Along P (fun _ T => Packet8SelectedRunningDisc T Cflow) := by
      obtain ⟨ceiling, B, hCeiling, hAllowance, _, hQuarter, hSmall, _, _⟩ :=
        s8Stopped_comparisonRunningPrices_of_diagonalFactor S Cflow hCp
          (L := 0) (factor := 0) le_rfl le_rfl
      obtain ⟨R, r, _, hR, hr, _, _, _, hRunning⟩ :=
        s8Stopped_runningRows_of_sampledShell_and_ordinaryCeiling
          hShort hG hMarked Cflow hκS hρLimit hCp hCeiling.le hAllowance hQuarter hSmall
      obtain ⟨σ, budget, hσ, hBudget, hMarkedAt⟩ := hMarked
      have hCold : ∀ᶠ β : ℝ in atTop, MOrd * coefficientRgMovingScale S.Cd.val S.cd.val β ≤ ceiling :=
        (by simpa only [coefficientRgMovingScale, mul_zero] using
          (firstBulkRate_tendsto_zero S.Cd.val S.cd.val S.cd.property).const_mul MOrd :
          Tendsto (fun β => MOrd * coefficientRgMovingScale S.Cd.val S.cd.val β) atTop (nhds 0)
        ).eventually_le_const hCeiling
      have hTori : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K, ∀ n : ℕ,
          ∃ L ∈ (F.D.slice β).tori, n ≤ (L.scale : ℕ) := by
        by_cases hne : F.K.Nonempty
        · exact (eventually_exists_torus_ge_scale hF.1 hne hF.2.2.2).mono fun _ hAt _ => hAt
        · exact Eventually.of_forall fun _ ξ => (hne ⟨ξ.val, ξ.property⟩).elim
      cases P with
      | mk eps scale bound packet space Bp q startP cold pick =>
        dsimp only at hB hq hs hb hPacket hε ha
        subst Bp q scale bound eps space
        have hp := eq_of_heq hPacket
        subst packet
        unfold P188.Along at hSize ⊢
        filter_upwards [eventually_ge_atTop start, hRunning, hMarkedAt, hCold, hWindows', hTori, hSize]
          with β hStartAt hRunning hMarkedAt hCold hWindowsAt hTori hSizeAt
        intro h ξ i sites
        let y := (pick β h ξ i sites).1.val
        let hm := (pick β h ξ i sites).1.property
        let critical := (pick β h ξ i sites).2
        obtain ⟨Nwin, hAt⟩ := hWindowsAt (cold β h)
        obtain ⟨L, hL, hN⟩ := hTori ξ Nwin
        have hShape : rgTorusShapeNorm L ≤ S.H.val :=
          ((F.D.slice β).bounded_shape L hL).trans ((F.D.shapeConstant_bound β (cold β h)).trans S.shape)
        obtain ⟨G, hTwist⟩ := physicalT3_exists_grid_of_twist L (fun _ => 1)
        have hUnit : IsUnitTwist G.twist :=
          hTwist.symm ▸ (show IsUnitTwist (fun _ => 1) from ⟨rfl, norm_one, norm_one⟩)
        have hReadAt := hRead β hStartAt ξ i sites
        obtain ⟨_, _, hRatios, hShell, _, hPoint, hOrd⟩ := hReadAt.2.1
        obtain ⟨frame, hf, hMember, _⟩ :=
          hAt ξ i y sites (hSizeAt h ξ i sites) (hm.trans_lt ENNReal.ofReal_lt_top) hL hN hShape G hUnit
        let pt : S8SelectorPoint S Nwin β :=
          S8SelectorPoint.ofComparisonFrame (cold β h) ξ i y (hSizeAt h ξ i sites) sites
            hL hN hShape G hUnit frame hf hMember
        obtain ⟨hRows, hWick, _⟩ := hRunning pt hm critical hRatios (fun j => (hShell j).2.2)
          hPoint (fun j => (hOrd j).2.trans (ENNReal.ofReal_le_ofReal hCold))
        exact ⟨R, B, r, ⟨hR, hAllowance, ⟨σ, budget.toReal, hσ,
          (hMarkedAt pt).trans_eq (ENNReal.ofReal_toReal hBudget.ne).symm⟩, hr, hRows⟩,
          fun j E => hWick j E (r E)⟩
    refine ⟨Cflow, BFlow, MOrd, KOrd, cPlanar, Cp, hFlow, hMOrd, hKOrd, hPlanar, hCp, hPlanarDegree, (le_max_right ..).trans hDegreeFloor,
      ?_, (fun _ _ hκ => hInitial.2.monoWeights (hκ.trans hκS) hρ₀ hρLimit), ?_, ?_, hDisc⟩
    · filter_upwards [eventually_ge_atTop start] with β hβ
      intro hstart ξ i sites
      have h := hRead β hβ ξ i sites
      exact ⟨h.1.1, h.2.1⟩
    · filter_upwards [eventually_ge_atTop start] with β hβ
      intro hstart ξ i sites
      exact (hRead β hβ ξ i sites).2.2
    · have hSqrt : Real.sqrt (P.s.val / 2) ≤ Real.sqrt S.s.val := by
        rw [hs]
        exact Real.sqrt_le_sqrt (half_le_self S.s.property.le)
      have hField : Cflow.ρ * Real.sqrt (P.s.val / 2) ≤ 1 := by
        calc
          _ ≤ S.ρ * Real.sqrt S.s.val :=
            mul_le_mul hρLimit hSqrt (Real.sqrt_nonneg _) (hρ₀.trans hρLimit)
          _ ≤ 2 * S.ρ * Real.sqrt S.s.val := by
            have hNonneg := mul_nonneg (hρ₀.trans hρLimit) (Real.sqrt_nonneg S.s.val)
            linarith only [hNonneg]
          _ ≤ 1 := hDegreeReserve.trans (min_le_left ..)
      let aEnv : P188.Pos := ⟨S.κ.val * Real.sqrt S.s.val / 8,
        by positivity [S.κ.property, S.s.property]⟩
      refine ⟨hField, aEnv, Kenvelope, Renvelope, hRenvelope, ?_, hEnvelope⟩
      calc
        _ ≤ (S.κ.val / 8) * Real.sqrt S.s.val :=
          mul_le_mul (div_le_div_of_nonneg_right hκS (by norm_num)) hSqrt
            (Real.sqrt_nonneg _) (by positivity [S.κ.property])
        _ = aEnv.val := by dsimp only [aEnv]; ring
  have hCausalCapsAligned := transferSelectedSeedCausalFlowCapsWithEnvelope (degreeFloor := degreeFloor)
    hWeight.symm hSupport.symm hSelection.symm hCausalCaps
  have hUniform' := transferHistoryFlowBounds hWeight.symm hSupport.symm hSelection.symm hUniform
  have hSeedAligned := transferSelectedMarkedSeed hWeight.symm hSupport.symm hSelection.symm hSeedAlong
  obtain ⟨hQuartic, hCorrected, hResponse⟩ :=
    selectedResponseAndSourceShellEstimates_of_heq hWeight.symm hSupport.symm hSelection.symm
      hQuartic hCorrected hResponse
  let P := Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    D A hPrinted (packet10StoppedP188RemergeScaleCap_spec hRem).1
  have hBoth : Packet8AtomicEventuallyOn P (fun A _ =>
      (∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      A.trajectory.SourceShellSummabilityByEdgeSet) := by
    obtain ⟨base, hAt⟩ := along_stopped P.hRun hResponse
    filter_upwards [eventually_ge_atTop base] with β₀ hCold
    intro hbase β hβ hb x y hx
    obtain ⟨B, hUV, hShell, hNative⟩ := hAt β₀ hCold β hβ hb x y hx
    exact ⟨⟨B, hUV, hShell⟩, hNative⟩
  have hPrepared := hBoth.mono fun _ hAt hbase β hβ hb x y hx => (hAt hbase β hβ hb x y hx).1
  have hSourceShell : Packet9SelectedNativeSourceShellByEdgeSetOn P :=
    hBoth.mono fun _ hAt hbase β hβ hb x y hx => (hAt hbase β hβ hb x y hx).2
  have hBulkResponse := packet8AtomicNativeBulkResponseOn_of_preparedTerms P hPrepared
  obtain ⟨B, hB, hFlow⟩ := hUniform'
  exact ⟨P, hWeight.trans hWeights, hCutoff, hRem, hVac, hQuartic, hCorrected,
    hBulkResponse, hSourceShell, hHistoryCap, ⟨B, hB, hFlow⟩,
    hist.choose_spec.2 P rfl hHistoryCap B hB hFlow, ⟨R, hR, hSeedAligned⟩,
    transferInitialDensityCalibration hWeight.symm hSupport.symm hSelection.symm hInitial.1,
    hTerminalCap, hPrepared, hCausalCapsAligned, hNewCap⟩

/-- Project the degree-floor producer while retaining its chosen run. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeedAndDegreeFloor
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (cap : P188.Pos → P188.Pos) (degreeFloor : P188.Pos → P188.Pos → P188.Pos → P188.Pos → ℝ) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedSeedCausalFlowCapsAlongWithDegreeFloor P.hRun.selection (degreeFloor P.hRun.support) ∧
      P.hRun.selection.s.val ≤ (cap P.hRun.support).val := by
  obtain ⟨P, hw, hcut, hrem, hvac, hq, hc, hResponse, hs, hHistoryCap, hUniform, hMark,
    hSeed, hCalibration, hTerminal, hPrepared, hFlow, hCap⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeedAndDegreeFloorAndEnvelope
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall cap degreeFloor
  exact ⟨P, hw, hcut, hrem, hvac, hq, hc, hResponse, hs, hHistoryCap, hUniform, hMark,
    hSeed, hCalibration, hTerminal, hPrepared, hFlow.toDegreeFloor, hCap⟩

/-- Keep the weighted seed and causal flow with the standard degree floor. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeed
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (cap : P188.Pos → P188.Pos) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedSeedCausalFlowCapsAlong P.hRun.selection ∧
      P.hRun.selection.s.val ≤ (cap P.hRun.support).val := by
  obtain ⟨P, hw, hcut, hrem, hvac, hq, hc, hr, hs, hhist, hunif, hmark, hseed, hcal,
      hterm, hprepared, hflow, hcap⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeedAndDegreeFloor
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall cap (fun _ _ _ _ => 2)
  exact ⟨P, hw, hcut, hrem, hvac, hq, hc, hr, hs, hhist, hunif, hmark, hseed, hcal,
    hterm, hprepared, hflow.toSeedCausalFlowCaps, hcap⟩

/-- Select one stopped run with the receiving, history and terminal scale
caps. The marked-seed selector also imposes its native scale and degree caps
before choosing the member. Retain the prepared response, support-indexed
shell bounds, marked seed and density calibration on this run. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithScaleCap
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (cap : P188.Pos → P188.Pos) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedCausalFlowCapsAlong P.hRun.selection ∧
      P.hRun.selection.s.val ≤ (cap P.hRun.support).val := by
  obtain ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected, hResponse,
    hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal, hPrepared,
    hCausal, hCap⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithSeed
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall cap
  exact ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected,
    hResponse, hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal,
    hPrepared, hCausal.toCausalFlowCaps, hCap⟩

/-- Select a stopped run retaining the causal flow, ordinary caps, history
mark and terminal shell cap on that run. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithCausalFlowCaps
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) ∧
      Packet8SelectedCausalFlowCapsAlong P.hRun.selection := by
  obtain ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected, hResponse,
    hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal, hPrepared, hCausal, _⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithScaleCap
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
      (fun support => packet10StoppedP188RemergeScaleCap support hPrinted)
  exact ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected,
    hResponse, hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal, hPrepared, hCausal⟩

/-- Select a stopped run with the history and terminal caps and the native
response and density calibration. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCap
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      P.hRun.selection.s.val ≤
        (receivingCap P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      Packet8AtomicQuarticOn P ∧ Packet8AtomicCorrectedOn P ∧
      (Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property)))) ∧
      Packet9SelectedNativeSourceShellByEdgeSetOn P ∧
      P.hRun.selection.s.val ≤
        (packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
          P.hRun.support.val P.hRun.support.property hPrinted).choose ∧
      (∃ B : ℝ, 0 < B ∧ P188.Along P.hRun.selection (fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history)) ∧
      Packet8C3OrdinaryHistoryMarkOn P ∧
      Packet9SelectedP188SeedFirstClauseOn P ∧
      P.hRun.selection.InitialDensityCalibration ∧
      Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall ∧
      Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) := by
  obtain ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected, hResponse,
    hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal, hPrepared, _⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithCausalFlowCaps
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
  exact ⟨P, hWeights, hCutoff, hRemerge, hReceiving, hQuartic, hCorrected, hResponse,
    hShell, hHistoryCap, hFlow, hHistory, hSeed, hCalibration, hTerminal, hPrepared⟩

end TiltedIsing.Impl.RG.Weak51
