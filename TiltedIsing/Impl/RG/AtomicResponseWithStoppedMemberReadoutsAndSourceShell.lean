-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedResponseAndSourceShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonMemberAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStopped
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryLinear
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedCommonRate
import TiltedIsing.Impl.RG.AtomicQuarticFromStoppedFlow

import TiltedIsing.Impl.RG.AtomicCorrectedFromStoppedMarkedRadius

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedResponse
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance atomicSourceShellStoppedMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Preserve the analytic response scale, degree and spatial reserves at selection. -/
@[expose] noncomputable def s8SelectionAnalyticSourceShellExtension
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) : S8SelectionTrialExtension F W :=
  let caps (sp q : P188.Pos) :=
    physicalPacketFive_selectedAnalyticResponse_of_markedRadiusAndSourceShell
      (F := F) (W := W) sp.val q.val sp.property q.property
  { scale := fun sp q => ⟨(caps sp q).choose, (caps sp q).choose_spec.choose_spec.1⟩
    parameter := ⟨1, one_pos⟩
    degree := fun sp q => ⟨(caps sp q).choose_spec.choose, (caps sp q).choose_spec.choose_spec.2.1⟩
    Result := fun S =>
      S.s.val ≤ (caps S.support S.floorRate).choose ∧
      (caps S.support S.floorRate).choose_spec.choose ≤ S.ε.val⁻¹ ∧
      S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val
    certify := fun S hs _ hDegree hSpatial _ _ _ _ =>
      ⟨S.Y, le_rfl, fun _ => ⟨hs, hDegree, hSpatial⟩⟩ }

/-- Retain the analytic response of the fixed pick alongside its stopped readout
and the corrected and quartic estimates. -/
theorem s8Stopped_p188MemberReadoutsWithResponse_of_selectedComparisonAndSourceShell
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
    (hSampled : S8SelectedStoppedSampledReserveAt S lo I C) (hMatch : S8SelectedCausalMatch S BFlow)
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
      ∃ (start : ℝ) (hStart : P.start ≤ start),
      ∀ β (hβ : start ≤ β) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
        let T := P188.run P β (hStart.trans hβ) ξ i sites
        T.IsMatched ∧ ∃ R : Packet10SectorStoppedNativeReadout T,
          PhysicalT3SourceAt (P.cold β (hStart.trans hβ))
            (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
            (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
            R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size S.H.val := by
  obtain ⟨P, K, cPlanar, Eseed, Etrim, hB, hq, hs, hb, hPacket, hε, ha,
    _, hPlanar, hEseed, hEtrim, hK, hCalc, hCost, hDegree, hRun⟩ :=
    s8Stopped_exists_p188Selection_of_selectedCausalMatch hF hG hPreflight C hSampled hBFlow.le hMatch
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
      exact ⟨κ, ρ, flow, hBounds, by simpa only [hB, hq] using hSize, hHistory⟩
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
          (hTori ξ Nwin) flow hD hHist hZ hFlow
      exact ⟨B, hUV, hTerms, hSummability⟩
  refine ⟨P, hB, hq, hs, hb, hPacket, hε, ha,
    ⟨⟨2 * BFlow, mul_pos (by norm_num) hBFlow⟩, hQuartic⟩, ⟨a, ⟨1, one_pos⟩, K, r, hr, hCorrected⟩, hResponse, start, hStart, ?_⟩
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
    obtain ⟨hLine, hPoint⟩ := hAt.2.2.1 T flow rfl hScale hZ hFlow hD hK (fun j => (hShell j).1)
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
      hFlow hD hAt.2.1 hHist hZ hSeed' hTrim (hShell 0).2.1 (fun k => (hShell k).2.2) j
    let choice := pick β h ξ i sites
    refine ⟨hMatched, ?_⟩
    exact hAt.2.2.2 (cold β h) ξ i choice.1.val sites hy choice.1.property choice.2
      hMatched hFinite hRatio hLine hPoint (fun j => (hOrd j).1) (fun j => (hOrd j).2)
      ⟨κFlow, ρFlow, flow, hInitial, hCausal, hFlow, hD, hHist, hZ, hTrim⟩

end TiltedIsing.Impl.RG.Packet3
