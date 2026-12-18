-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerExactTrialSelection
import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedPressureCaps
import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonMemberUniformDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedMemberReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryLinear
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedCommonRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCaps
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 PhysicalT3Successor Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal

local notation "Pos" => {x : ℝ // 0 < x}

local instance exactCompactReadoutsOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Choose the pressure and response reserves before selecting the S-8 family.
Use the matched run on that family for the analytic response, pressure, and
the uniform-disc comparison with its two-sided normalization. -/
theorem physicalPacketFive_alignedS8Readouts_of_compactOmission
    {F : Family} (hF : Admissible F) (sites : ℕ ≃ HexCoord)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hB : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) (hOmission : PacketFiveCompactS8Omission F hL hP)
    (W : CoefficientRgCompactLiquidWeightSet) (ε : Pos) (hW : Nonempty W.weights) :
    ∃ (S : S8Selection F W) (Buv rate : ℝ) (Nseed : ℝ → ℕ) (lower upper Cr : Pos)
        (r stopRadius error : Finset CoefficientRgEdge → ℝ),
      max 1 F.D.shapeConstant ≤ S.H.val ∧ (∀ E, 0 < r E) ∧ (∀ E, 0 < stopRadius E) ∧
      (∀ E, 0 < error E) ∧
      PacketFiveAlignedS8MemberReadouts S ε.val Buv rate Nseed lower upper Cr r stopRadius error sites := by
  obtain ⟨parameter, hParameter, hPressure⟩ :=
    physicalPacketFive_selectedVacuumPressure_of_separateCaps_and_ordinaryBounds
      (F := F) W hL hP ε.val ε.property
  choose pressureCap hPressureCap hPressure using fun sp : Pos => hPressure sp.val sp.property
  choose responseCap degreeMin hResponseCap hDegreeMin hResponse using
    fun sp q : Pos => physicalPacketFive_selectedAnalyticResponse_of_markedRadius
      (F := F) (W := W) sp.val q.val sp.property q.property
  let scale (sp q : Pos) : Pos :=
    ⟨min (pressureCap sp) (responseCap sp q), lt_min (hPressureCap sp) (hResponseCap sp q)⟩
  let extension : S8SelectionTrialExtension F W :=
    { scale := scale
      parameter := ⟨parameter, hParameter⟩
      degree := fun sp q => ⟨degreeMin sp q, hDegreeMin sp q⟩
      Result := fun S => S.s.val ≤ (scale S.support S.floorRate).val ∧ S.b ≤ parameter ∧
        degreeMin S.support S.floorRate ≤ S.ε.val⁻¹ ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val
      certify := fun S hs hb hDegree hSpatial _ _ _ _ =>
        ⟨S.Y, le_rfl, fun _ => ⟨hs, hb, hDegree, hSpatial⟩⟩ }
  let H : Pos := ⟨max 1 F.D.shapeConstant, zero_lt_one.trans_le (le_max_left ..)⟩
  obtain ⟨S, p, ext, lo, I, ci, cg, BFlow, a, C, N, budget, principalRate, hlo, hFree, hH,
    _, hRatio, hA, hTrial, hMarked, hGuards, hShort, hρ, _, hComparison, hScaleCaps,
    hScalar, _, hStopped, hSampled, hI, hInv, _, hcg, hNative, hBFlow, hMatch, hLong,
    hcd, hcdp, ⟨e, Kpoint, Cp, he, hKpoint, hCp, hPoint⟩, hReceive⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCaps F hF W hW
      hL hP hbulk hB hPrinted extension (fun _ _ => ⟨1, one_pos⟩)
      H (le_max_left ..) (le_max_right ..) ⟨2, by norm_num⟩ le_rfl
  rcases hTrial with ⟨hs, hbParam, hDegree, hSpatial⟩
  have hShape : max 1 F.D.shapeConstant ≤ S.H.val := hH.ge
  obtain ⟨Buv, rate, Nseed, hBuv, hWindows⟩ :=
    s8Stopped_preparedWindowSeedFloor_of_selectedContracts_and_omission S p N lo hlo hGuards
      hStopped hFree hcd hcdp hLong hShort budget principalRate
      (fun n hn => (hReceive n hn).2.2) (fun n hn => (hReceive n hn).1)
      (fun n _ => hOmission W hW S p n lo hlo hGuards hStopped hRatio hA)
  have hWindowsAt : ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b)
          (sites : ℕ ≃ HexCoord), ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hb ξ i y sites, S8NativeWindowsAt hb ξ i y sites hw Nwin Buv rate.val :=
    hWindows.mono fun β hAt hb => ⟨Nseed β, hAt hb (Nseed β) le_rfl⟩
  obtain ⟨Cr, hCr, r, hr, hAnalytic⟩ :=
    hResponse S.support S.floorRate S rfl (hs.trans (min_le_right ..)) hDegree hSpatial
      hMarked BFlow hBFlow
  have hLegacy := hStopped.toS8SelectedStoppedPreflightLegacy
  obtain ⟨P, K, cPlanar, Eseed, Etrim, hCdEq, hcdEq, hsEq, hbEq, hPEq, hεEq, hAEq,
    _, hPlanar, hEseed, hEtrim, hK, hCalc, hCost, hDegreeCost, hRun⟩ :=
    s8Stopped_exists_p188Selection_of_selectedCausalMatch hF hGuards hLegacy C hSampled hBFlow.le hMatch
  obtain ⟨_, _, _, _, _, _, _, hκS, hρS, _⟩ := hSampled
  have hρpos := zero_lt_one.trans_le C.rho_ge_one
  have hρS' : C.ρ ≤ S.ρ :=
    (show C.ρ ≤ 2 * C.ρ by linarith only [hρpos]).trans hρS
  obtain ⟨d₀, MOrd, hd₀, hMOrd, hOrdinary⟩ :=
    Packet8NativeTrajectoryAt.nativePrepared_allOrdinaryCaps_of_coldMatch_and_seedCaps
      C hCalc (S := Eseed) (E := Etrim) hBFlow.le
  have hCold := (firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property).eventually_le_const hd₀
  have hCommon :=
    s8Stopped_commonRateShells_of_selectedBounds S hBFlow.le he C.κ_pos.le hKpoint hPoint
      (c₁ := C.c₁) (cPlanar := cPlanar)
  have hRead :=
    s8Stopped_memberReadout_of_uniformComparisonRows_withUniformDiscAndVacuum hF S hW hL hP hShort
      hGuards hScaleCaps hMarked C hκS hρS' hρ ((le_max_left ..).trans hShape) hI hInv hlo hCp
      hPlanar hCost hDegreeCost hCalc hMOrd.le hBuv rate.property hBFlow hEtrim.le hcg hLegacy
      hScalar hComparison hNative hWindowsAt
  obtain ⟨lower, upper, stopRadius, error, hLower, hUpper, hRadius, hRead⟩ := hRead
  let cGram := lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar
  have hΓ : cPlanar ≤ cGram := le_max_left ..
  have hGram : 0 < cGram := hPlanar.trans_le hΓ
  have hWeight : (25 / 4 : ℝ) * Real.sqrt cGram ≤ C.ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num : (25 / 4 : ℝ) ≤ 50) (Real.sqrt_nonneg _)).trans
      hDegreeCost
  have hPressure := hPressure S.support S rfl (hs.trans (min_le_left ..)) hbParam
    C.κ C.ρ C.c₁ cPlanar cGram MOrd C.κ_pos hρpos C.c₁_pos.le hGram hΓ hMOrd.le hWeight
  have hTori : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
      ∃ U : RGTorusShape, U ∈ (F.D.slice β).tori ∧ Nseed β ≤ U.scale := by
    by_cases hKne : F.K.Nonempty
    · filter_upwards [eventually_exists_torus_ge_scale hF.1 hKne hF.2.2.2] with β hAt
      exact fun _ => hAt (Nseed β)
    · exact Eventually.of_forall fun _ ξ => (hKne ⟨ξ.val, ξ.property⟩).elim
  refine ⟨S, Buv, rate.val, Nseed, ⟨lower, hLower⟩, ⟨upper, hUpper⟩, ⟨Cr, hCr⟩, r, stopRadius,
    fun E => max 1 (error E), hShape, hr, hRadius, fun E => zero_lt_one.trans_le (le_max_left ..), ?_⟩
  cases P with
  | mk eps s b packet a' B q start cold pick =>
    dsimp only at hCdEq hcdEq hsEq hbEq hPEq hεEq hAEq
    subst B q s b eps a'
    have hp := eq_of_heq hPEq
    subst packet
    filter_upwards [eventually_ge_atTop start, hCold, hCommon, hRead, hWindows, hAnalytic, hPressure,
      hTori] with β hStart hCold hCommon hRead hWindows hAnalytic hPressure hTori
    obtain ⟨floor, hRead⟩ := hRead
    refine ⟨floor, ?_⟩
    intro hb ξ i
    let choice := pick β hStart ξ i sites
    let y := choice.1.val
    let hm := choice.1.property
    let critical := choice.2
    let d := coefficientRgMovingScale S.Cd S.cd β
    let T : Packet8NativeTrajectoryAt hb ξ.property i.val d :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
    obtain ⟨hy, hMatched, hScale, hFinite, hSeed, κFlow, ρFlow, flow, hInit, hCausal,
      hFlow, hD, hHist, hZ, hTrim, hRatio, hShell⟩ := hRun β hStart ξ i sites
    obtain ⟨hLine, hPoint⟩ := hCommon T flow rfl hScale hZ hFlow hD hK (fun j => (hShell j).1)
    have hs₀ : 0 < infraredScale T.native.shell 0 :=
      div_pos T.native.shell.dStar.property (pow_pos zero_lt_two _)
    have hSeed' : T.compensated.normAt (Real.sqrt 2 * C.κ) C.ρ (infraredScale T.native.shell 0) ≤
        ENNReal.ofReal (Eseed * d) := calc
      _ ≤ T.compensated.normAt (Real.sqrt 2 * C.κ) (2 * C.ρ) (infraredScale T.native.shell 0) :=
        T.compensated.normAt_le_of_degreeWeight_le hs₀.le hρpos.le (by linarith only [hρpos])
      _ ≤ T.compensated.normAt (2 * C.κ) (2 * C.ρ) (infraredScale T.native.shell 0) :=
        T.compensated.normAt_le_of_spatialWeight_le hs₀.le
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) C.κ_pos.le)
      _ ≤ _ := hSeed
    have hOrd j := hOrdinary T hMatched flow (by norm_num [criticalHistoryExponent])
      hFlow hD hCold hHist hZ hSeed' hTrim (hShell 0).2.1 (fun k => (hShell k).2.2) j
    have hw : S8MarkedAt hb ξ i y sites := hm.trans_lt ENNReal.ofReal_lt_top
    have hWindow : S8NativeWindowsAt hb ξ i y sites hw (Nseed β) Buv rate.val :=
      hWindows hb (Nseed β) le_rfl ξ i y sites hy hw
    obtain ⟨response, hCrEq, hResponseScale, hResponseRadius, hUV, hTerms⟩ :=
      hAnalytic hb ξ i y sites hy hm critical hWindow (hTori ξ) flow hD hHist hZ hFlow
    obtain ⟨R, hError, hFloor, hVacuum, hDisc, hNorm, hSource⟩ :=
      hRead hb ξ i y sites hy hm critical hMatched hFinite hRatio hLine hPoint
        (fun j => (hOrd j).1) (fun j => (hOrd j).2)
        ⟨κFlow, ρFlow, flow, hInit, hCausal, hFlow, hD, hHist, hZ, hTrim⟩
    let R' : Packet10SectorStoppedNativeReadout T := { R with error := fun E => max 1 (error E) }
    have hFloor' : R'.size = floor := hFloor
    refine ⟨y, critical, hy, hm, hMatched, hWindow, R', response, rfl, hFloor', hCrEq,
      hResponseScale, hResponseRadius, hUV, hTerms, hDisc, ?_, ?_, ?_⟩
    · rw [hFloor']
      exact hNorm
    · change |hmsosCanonicalBulkExponent _ R.vacuum - _ - _| ≤ ε.val
      rw [hVacuum]
      refine hPressure hb ξ i y sites hy hw (fun j => ?_) (fun j => (hOrd j).1) hGram
      change SourceRGShellBounds T.native j C.κ C.c₁ cPlanar
        (PhysicalT2BulkHistory.shells (movingNativeChart T.outer) T.compensated j)
      rw [T.nativeShells_eq_shells hMatched j]
      exact hLine j
    · intro E U hU hUShape hUSize X hX twist hTwist hUnit
      apply (hSource E U hU hUShape (by simpa only [hFloor'] using hUSize) X hX twist hTwist hUnit).trans
      have hErr : error E ≤ R'.error E := le_max_right ..
      gcongr
      rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume]
      exact (Real.exp_pos _).le

/-- Build the stopped producer from the common compact omission callback. -/
theorem packet10_stoppedProducersOn_exactChart_of_compactOmission
    (F : Family) (hF : Admissible F) (sites : ℕ ≃ HexCoord)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hB : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) (hksw : KSWDraft.Theorem1Statement)
    (hOmission : PacketFiveCompactS8Omission F hL hP) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.weights = s8PreparedWeightSet_exactChart F hF ∧ Nonempty D.weights.weights :=
  packet10_stoppedProducersOn_exactChart_of_alignedS8Readouts_and_compactOmission
    F hF sites hL hP hbulk hB hPrinted hksw
    (physicalPacketFive_alignedS8Readouts_of_compactOmission hF sites hL hP hbulk hB hPrinted hOmission)
    hOmission

#check packet10_stoppedProducersOn_exactChart_of_compactOmission

end TiltedIsing.Impl.RG.Weak51
