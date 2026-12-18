-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCaps
public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.RG.StoppedProducerExactRemergeChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMixedScaleProfile
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal

local notation "receivingCap" => selectedNativeReceivingVacua_of_proposition10

private theorem selectedResponseEstimates_of_heq {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hWeight : W = W') (hSupport : support = support') (hSelection : HEq P P')
    (hQuartic : ∃ L : P188.Pos, P188.Along P (fun d T => |T.quarticLimit| ≤ L.val * d))
    (hCorrected : ∃ (a c K : P188.Pos) (r : ℝ≥0), 0 < r ∧
      P188.Along P (fun _ T => P188.Corrected T a c K r))
    (hResponse : P188.Along P fun _ T => ∃ B : HmsosCanonicalAnalyticBulkResponse,
      (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
      ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) :
    (∃ L : P188.Pos, P188.Along P' (fun d T => |T.quarticLimit| ≤ L.val * d)) ∧
      (∃ (a c K : P188.Pos) (r : ℝ≥0), 0 < r ∧
        P188.Along P' (fun _ T => P188.Corrected T a c K r)) ∧
    (P188.Along P' fun _ T => ∃ B : HmsosCanonicalAnalyticBulkResponse,
      (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
      ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) := by
  subst W' support'
  cases eq_of_heq hSelection
  exact ⟨hQuartic, hCorrected, hResponse⟩

private theorem nativeResponseTerms_cast
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d₁ d₂ : ℝ} (hd : d₁ = d₂)
    (T : Packet8NativeTrajectoryAt hb hx w d₁) (B : HmsosCanonicalAnalyticBulkResponse)
    (hUV : ∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E))
    (hShell : ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) :
    (∀ E, (B.sourceFunctional E).ultraviolet = (hd ▸ T).uvSource (E := E)) ∧
    ∀ E j, (B.sourceFunctional E).scaleTerm j = (hd ▸ T).shellSource (E := E) j := by
  subst d₂
  exact ⟨hUV, hShell⟩

private theorem atomicResponse_of_alignedRun
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (h : P188.Along P.hRun.selection fun _ T => ∃ B : HmsosCanonicalAnalyticBulkResponse,
      (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
      ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) :
    Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
      ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))) := by
  apply packet8AtomicNativeBulkResponseOn_of_preparedTerms P
  obtain ⟨start, hAt⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (max start P.hRun.cutoff)] with β₀ hCold
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hβ' : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q
      P.hRun.cutoff).threshold ≤ β :=
    max_le ((le_max_left _ _).trans hβ)
      (((le_max_right start P.hRun.cutoff).trans hCold).trans hβ₀)
  let chart := Q.pressureChart β A.stopped hb x y hx
  let i : Q.weights.weights :=
    ⟨chart.data.weights A.point.val A.point.property, chart.weights_mem A.point.val A.point.property⟩
  obtain ⟨hs, sites, hd, hRun⟩ := P.hRun.run_eq β hβ' hb x y hx
  have hTrace := packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx
  have hRun' : (Q.trajectory β A.stopped hb x y hx A.point.val A.point.property).val =
      (hd ▸ P188.run P.hRun.selection β hs ⟨(x, y), hx⟩ i sites) := hRun
  obtain ⟨B, hUV, hShell⟩ :=
    hAt β (((le_max_left start P.hRun.cutoff).trans hCold).trans hβ₀) hs ⟨(x, y), hx⟩ i sites
  change ∃ B : HmsosCanonicalAnalyticBulkResponse,
    (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
    ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j
  rw [show A.trajectory = _ from hTrace, hRun']
  exact ⟨B, nativeResponseTerms_cast hd _ B hUV hShell⟩

/-- The inputs produce a common stopped run for the quartic, corrected
and native bulk response estimates, with the receiving-vacuum cap on its scale. -/
theorem packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOn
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
      Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))) := by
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
    ⟨min rem.val vac.choose, lt_min rem.property vac.choose_spec.1⟩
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
    _, hRatio, hA, hTrial, hMarked, hG, hShort, hρ, _, hComparison, hScaleCaps, hScalarScale, hExtra,
    hStopped, hSampled, hI, hInv, _, hcg, hNative, hFlow, hMatch, hLong, hcd, hcdp,
    ⟨e, K, Cp, he, hK, hCp, hPoint⟩, hSection⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCaps F hF C.weights hW
      hL hP hBulk hBrouwer hPrinted (s8SelectionAnalyticResponseExtension F C.weights) extraScale H hH hShapeH ⟨2, by norm_num⟩ le_rfl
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
  obtain ⟨P, _, _, hs, _, _, _, _, hQuartic, hCorrected, hResponse, start, hStart, hRead⟩ :=
    s8Stopped_p188MemberReadoutsWithResponse_of_selectedComparison hF S hW hL hP hShort hG hScaleCaps hMarked hTrial
      Cflow hρ (hSizeH.symm ▸ hH) hI hInv hlo hcg hFlow (le_max_left ..) rateUV.property
      hStopped.toS8SelectedStoppedPreflightLegacy hSampled hMatch hScalarScale
      hComparison hNative hWindows' he hK hCp hPoint
  have hShapeC : C.shape ≤ S.H.val := by rw [hSizeH]; exact le_max_right ..
  obtain ⟨D, hChart, ⟨A, hSupport, hSelection, hScale, hCutoff⟩, _⟩ :=
    packet10_stoppedProducers_of_p188MemberReadoutsOn hF C P sites hStart hShapeC cutoff
      (fun β hβ ξ i => hRead β hβ ξ i sites)
  have hWeight : D.weights = C.weights :=
    (congrArg Packet10SectorLawChartInputsOn.weights hChart).trans
      (show (C.raiseThreshold start).weights = C.weights from rfl)
  have hCap : A.selection.s.val ≤ (extraScale A.support p).val := by
    simpa only [hScale, hs, hSupport] using hExtra
  have hRem : A.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap A.support hPrinted).val :=
    hCap.trans (min_le_left _ _)
  have hVac : A.selection.s.val ≤ (receivingCap A.support.val A.support.property hPrinted).choose :=
    hCap.trans (min_le_right _ _)
  obtain ⟨hQuartic, hCorrected, hResponse⟩ :=
    selectedResponseEstimates_of_heq hWeight.symm hSupport.symm hSelection.symm
      hQuartic hCorrected hResponse
  let P := Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    D A hPrinted (packet10StoppedP188RemergeScaleCap_spec hRem).1
  exact ⟨P, hWeight.trans hWeights, hCutoff, hRem, hVac, hQuartic, hCorrected,
    atomicResponse_of_alignedRun P hResponse⟩

end TiltedIsing.Impl.RG.Weak51
