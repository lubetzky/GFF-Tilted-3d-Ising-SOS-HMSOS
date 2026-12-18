-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.S8SelectedCausalMatchExactScale
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeMatchedMemberExactScale

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ExplicitComparisonCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuterExplicitRate
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneOddVanishing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitRateCappedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPlaneExitPositiveReindex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalJointMemberInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFixedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixPatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSelectorCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceComparisonSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProviderInverse
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVGeneralDegreeCaps
import TiltedIsing.Impl.RG.CriticalFlowProposition10
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedBase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePlanarSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSelector
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceFrame
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDerivativeSignedLimitsOnMember
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ReceiverOutput
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceUniform
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSelectedScalar
public import TiltedIsing.Impl.RG.CriticalFlowNativeReference
public import TiltedIsing.Impl.RG.CriticalFlowMatchedShells
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantDegreeFloor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusCovarianceCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceLongNativePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedEndpoint
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedRows

/-! # The joint S-8 selection on its short pressure packing -/

public section

namespace TiltedIsing.Impl.RG.Packet3
open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal FirstSourceGaussianBanach Topology
attribute [local instance] siteVacuumRing siteVacuumExternalSMul
local instance s8MarkedSeedInversePackingOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
/-- The all-radius first marked norm bound at the spatial and degree weights
of the selected member. -/
@[expose] def S8SelectedMarkedSeed {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧ ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∀ ρ : ℝ≥0, ρ ≤ R →
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
          (S.P.packing i) sites y) S.A S.markDegree ρ ≤
            ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β + S.Cd.val * ρ)

/-- Choose both stopped Gram reserves with an inverse cutoff that also bounds
the physical and native chart inverses uniformly over the selected members. -/
theorem s8Selection_exists_equalChartHalves_withComparisonInverseGuardAndMarkedSeedAndDegreeFloor
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (stoppedScale : Pos → Pos → Pos)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) (degreeFloor : Pos → Pos → Pos → Pos → ℝ)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (selectedCap : Pos) (aLong pr extBound : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound) (hFree : ∀ i : W.weights, pr ≤ freeDimerPressure i.val),
      S.A.val = S.floorRate.val * Real.sqrt S.s.val ∧
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedMarkedSeed S ∧ S.s.val ≤ (stoppedScale S.support ⟨pr, hPr⟩).val ∧
      S8SelectedLongNativeCaps S pr ∧ S8SelectedShortCaps S aLong pr ∧
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.P.C.externalMass ≤ extBound ∧
      (∀ _i : W.weights, 3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 16 * S.support.val ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedStoppedPreflight S hexistence hparity ⟨pr, hPr⟩ lo hlo ∧
          S8SelectedNativeComparison S lo I c₁ cΓ ∧
          (∃ Cflow : JetFlowConstants, max 2 (degreeFloor S.support ⟨Cflow.κ, Cflow.κ_pos⟩
            ⟨Cflow.c₁, Cflow.c₁_pos⟩ ⟨Cflow.cΓ, Cflow.cΓ_pos⟩) ≤ Cflow.ρ ∧
            50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ Cflow.ρ ∧
            (Nonempty W.weights → S8SelectedExplicitComparisonCaps S hexistence hparity
              ⟨pr, hPr⟩ hlo hExt (zero_lt_one.trans_le Cflow.rho_ge_one) hFree) ∧
            S8SelectedStoppedSampledReserveAt S lo I Cflow)) ∧
        (∃ C > 0, S8SelectedCausalMatch S C ∧ S8SelectedCausalMatchExactScale S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  rcases H with ⟨H, hH⟩
  obtain ⟨support, exteriorRate, extBound, pr, hSupport, hExterior, hExtBound, hpr, hpressure, hSelect⟩ :=
    generalFamilyVacuumPacketOneMemberWithExplicitComparisonRate_of_packingChoice
      F hF W hexistence hparity hbulk
  have hprW : ∀ w ∈ W.weights, pr ≤ freeDimerPressure w := fun w hw => hpressure ⟨w, hw⟩
  let vacuumSpec := physicalTorusNativeRepeatedVacuum_of_commonChart F.D hexistence hparity W
    support pr hSupport hpr hprW
  let referenceSpec := criticalReference_admissible_on_packetOneMember support hSupport
  obtain ⟨_, _, hCapReference, _, _, _⟩ := Classical.choose_spec referenceSpec
  obtain ⟨capSampled, eSampled, κSampled, cSampled, gSampled, hCapSampled, heSampled,
    hκSampled, hcSampled, hgSampled, hSampled⟩ :=
    physicalPacketFour_matchedShells_of_supportBound support hSupport
  obtain ⟨lo, hlo, κVac, I, c₁, cΓ, hκVac, hI, hInvCap, hc₁, hcΓ, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_withInverseGuard
      F.D hexistence hparity W support H hSupport hH hShape
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
  obtain ⟨κCalc, hκCalc, hCalc⟩ :=
    @jetFlow_choose_calculus_constants_with_degreeFloorAtSpatialWeight lastMode_commonF54SamplingKernel
  let receiveSpec :=
    physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows 𝓕 F.D
      hexistence hparity W hSupport hH hlo
  let capReceive := Classical.choose receiveSpec
  have ⟨hCapReceive, hReceive⟩ := Classical.choose_spec receiveSpec
  obtain ⟨capVac, hCapVac, hProvider⟩ := hProvider
  obtain ⟨capUV, κUV, _, cΓUV, hCapUV, hκUV, _, hcΓUV, hCold⟩ :=
    physicalT3_nativePlanarSeed_of_matchedParameter W support hSupport
  obtain ⟨κInd, hκInd, hNorm⟩ := physicalT3_nativePreparedNorm_of_matchedSeed_and_baseBudget
  obtain ⟨capShell, ηShell, κShell, ci, cg, cP, hCapShell, hηShell, hκShell, hci, hcg, hcP,
    hShell⟩ := runningShellControls_of_history_on_member support hSupport
  obtain ⟨capRes, κres, CintRes, CgramRes, CpointRes, CintRes', CgramRes', CpointRes',
    hcapRes, hκres, hCintRes, hCgramRes, hCpointRes, hCintRes', hCgramRes', hCpointRes',
    hSupportShell⟩ :=
    vacuumPlanar_selectedShells_of_supportBound support hSupport
  obtain ⟨capLine, κline, CiLine, CgLine, hCapLine, hκline, hCiLine, hCgLine, hLine⟩ :=
    uvPrincipal_shellControl_uniform support hSupport
  let cRecv := max c₁ CiLine
  have hcRecv : 0 < cRecv := hc₁.trans_le (le_max_left ..)
  obtain ⟨κ₁, hκ₁, hChart⟩ :=
    uvPlaneChartMassAt_exists_of_selector_with_scaleRatio
      F.D hexistence hparity W support hSupport
  let cPl := min (exteriorRate/2) (κ₁/4)
  have hcPl : 0 < cPl := lt_min (by positivity) (by positivity)
  obtain ⟨capField, ηField, εHist, hCapField, hηField, hηFieldSmall, hεHist, hField⟩ :=
    fieldUnitsAt_of_member support hSupport
  obtain ⟨capGaussian, hCapGaussian, hGaussian⟩ := gaussianAt_of_caps support hSupport
  obtain ⟨κBase, hκBase, hBase⟩ := physicalT3_nativeIncomingBase_of_matchedSeed ci cg hci hcg
  let κwork0 := min (min (min κVac κInd) (min κBase (κShell/2))) (min (κUV/4) (exteriorRate/16))
  have hκwork0 : 0 < κwork0 := lt_min (lt_min (lt_min hκVac hκInd)
    (lt_min hκBase (by positivity))) (lt_min (by positivity) (by positivity))
  obtain ⟨capCorr, κCorr, CiCorr, CgCorr, CpCorr, _, _, _, hCapCorr, hκCorr, hCiCorr,
    hCgCorr, _, _, _, _, hCorr⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  let κworkBase := min κwork0 (min (κ₁/2) κCorr)
  have hκworkBase : 0 < κworkBase := lt_min hκwork0 (lt_min (by positivity) hκCorr)
  let Dlong := 8 * Real.sqrt 3 * H
  have hDlong : 0 < Dlong := by dsimp only [Dlong]; positivity
  let sp : Pos := ⟨support, hSupport⟩
  obtain ⟨bRate, cInt, shortGram, hbRate, hcInt, hcGram, hCorrection⟩ :=
    uvSectionS8Short_correctionCaps_of_supportBound W hSupport
  let ηShort := pr / 32
  have hηShort : 0 < ηShort := by dsimp [ηShort]; positivity
  obtain ⟨rowRate, hRowRate, hShortPacking⟩ :=
    uvSectionS8Short_packingWithInverseCovarianceCaps_beforeDegree
      W hexistence hparity hSupport hH hlo hpr
  let κprincipal := min (min (principalShellRate sp).val (bRate / 2)) rowRate
  have hκprincipal : 0 < κprincipal :=
    lt_min (lt_min (principalShellRate sp).property (by positivity)) hRowRate
  let κPlanar := s8LongNativePlanarShellRate sp
  let κNative := min (min κres κline) κPlanar
  have hκNative : 0 < κNative :=
    lt_min (lt_min hκres hκline) (s8LongNativePlanarShellRate_pos sp)
  obtain ⟨κwork, hκwork, hWorkBase, hLongExt, hLongShell, _, hFastNative⟩ :=
    s8SpatialWeightForLongPrincipal hκworkBase hDlong hExterior
      hκprincipal hκShell hκNative
  let aLong := Dlong * κwork / 2
  change 3 * aLong ≤ κprincipal at hLongShell
  change 3 * aLong ≤ exteriorRate at hLongExt
  have hWork0 : κwork ≤ κwork0 := hWorkBase.trans (min_le_left ..)
  have hWork₁ : κwork ≤ κ₁/2 := (hWorkBase.trans (min_le_right ..)).trans (min_le_left ..)
  have hWorkCore : κwork ≤ min (min κVac κInd) (min κBase (κShell/2)) :=
    hWork0.trans (min_le_left ..)
  have hWorkInd : κwork ≤ κInd := (hWorkCore.trans (min_le_left ..)).trans (min_le_right ..)
  have hWorkExterior : κwork ≤ exteriorRate/16 :=
    hWork0.trans ((min_le_right ..).trans (min_le_right ..))
  let κ := κwork/2
  let space := κwork/2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hSpace : 0 < space := hκ
  have hWork : κ+space = κwork := by dsimp only [κ, space]; ring

  obtain ⟨cR, hcR, hNorm⟩ := hNorm κwork hκwork hWorkInd
  let Ltrim := 4*cR*jetKernelOneStepSelfConstant
  have hLtrim : 0 ≤ Ltrim := mul_nonneg (by positivity) jetKernelOneStepSelfConstant_nonneg
  let κcmp : Pos := ⟨min κ (min κCalc (κSampled / 2)),
    lt_min hκ (lt_min hκCalc (half_pos hκSampled))⟩
  let gPhysical := lastMode_physicalShellGramCost H I lo cSampled gSampled
  have hgPhysical : gSampled ≤ gPhysical := le_max_left ..
  have hgPhysicalPos : 0 < gPhysical := hgSampled.trans_le hgPhysical
  let ρmin := max 2 (degreeFloor ⟨support, hSupport⟩ κcmp
    ⟨cSampled, hcSampled⟩ ⟨4 * gPhysical, by positivity⟩)
  obtain ⟨Ccmp, hCcmpκ, hCcmp₁, hCcmpΓ, hDegreeFloor, hCcmp⟩ := hCalc κcmp
    ((min_le_right ..).trans (min_le_left ..)) (max ρmin (50 * Real.sqrt cGram))
    cSampled (4 * gPhysical) hcSampled (by positivity)
  have hSelectedRate : (⟨Ccmp.κ, Ccmp.κ_pos⟩ : Pos) = κcmp := Subtype.ext hCcmpκ
  have hSelectedDegree : max 2 (degreeFloor ⟨support, hSupport⟩ ⟨Ccmp.κ, Ccmp.κ_pos⟩
      ⟨Ccmp.c₁, Ccmp.c₁_pos⟩ ⟨Ccmp.cΓ, Ccmp.cΓ_pos⟩) ≤ Ccmp.ρ := by
    rw [hSelectedRate, show (⟨Ccmp.c₁, Ccmp.c₁_pos⟩ : Pos) = ⟨cSampled, hcSampled⟩ from Subtype.ext hCcmp₁,
      show (⟨Ccmp.cΓ, Ccmp.cΓ_pos⟩ : Pos) = ⟨4 * gPhysical, by positivity⟩ from Subtype.ext hCcmpΓ]
    exact (le_max_left ..).trans hDegreeFloor
  have hCost : gPhysical ≤ Ccmp.cΓ := by rw [hCcmpΓ]; linarith
  have hDegree : 50 * Real.sqrt gPhysical ≤ Ccmp.ρ := by
    have h := Ccmp.gram_reserve
    rw [hCcmpΓ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
      ← mul_div_assoc, div_le_iff₀ (by linarith [Ccmp.rho_ge_one])] at h
    linarith [Real.sqrt_nonneg gPhysical]
  obtain ⟨ρ, hρ, hVacGram, hGridGram, hTrimGram, hUVGramBound, hCorrGram, hGram, hGram', hCcmpρ⟩ :=
    s8ShortGramWeight cΓ cGram Ltrim cg cΓUV CgCorr shortGram CgramRes' (2 * Ccmp.ρ) hLtrim
  let ρW : Pos := ⟨Ccmp.ρ, zero_lt_one.trans_le Ccmp.rho_ge_one⟩
  have hρW : 2 ≤ ρW.val := (le_max_left 2 _).trans ((le_max_left ..).trans hDegreeFloor)
  let ρwork := (5/4)*ρ
  let rateArg : {x : ℝ // 0 < x} := ⟨exteriorRate, hExterior⟩
  have hN4 : ∀ (sp rt : {x : ℝ // 0 < x}), ∃ S bCap degree₄ C₀ : ℝ,
      0 < S ∧ 0 < bCap ∧ 0 < degree₄ ∧ 0 < C₀ ∧ _ := fun sp rt =>
    physicalPacketFour_nativeMatchedEndpoint_on_markedMemberExactScale F W hexistence hparity
      sp.val sp.property rt.val rt.property
      (physicalPacketFour_trajectoryComparison_of_proposition10 sp.val sp.property hPrinted)
      hBrouwer
  choose packetScale packetB packetDegree packetC₀ hPacketScale hPacketB hPacketDegree
    hPacketC₀ hPacketMember using hN4
  let selectorDegree : ℝ := 2
  have hρwork : 0 < ρwork := by dsimp only [ρwork]; linarith only [hρ]
  let extraDegree := (extension.degree ⟨support, hSupport⟩ rateArg).val
  let degree := max extraDegree (max selectorDegree (packetDegree ⟨support, hSupport⟩ rateArg))
  let ε : ConditionalRGDegreeParameter :=
    ⟨(max (2*ρwork) degree + 1)⁻¹, by positivity,
      inv_lt_one_of_one_lt₀ (by linarith only [hρwork, le_max_left (2*ρwork) degree])⟩
  have hSelectorDegreeBound : selectorDegree ≤ ε.val⁻¹ := by
    have hd : selectorDegree ≤ degree := (le_max_left ..).trans (le_max_right ..)
    simp only [ε, inv_inv]; linarith only [le_max_right (2*ρwork) degree, hd]
  have hPacketDegreeBound : packetDegree ⟨support, hSupport⟩ rateArg ≤ ε.val⁻¹ := by
    have hd : packetDegree ⟨support, hSupport⟩ rateArg ≤ degree := (le_max_right ..).trans (le_max_right ..)
    simp only [ε, inv_inv]; linarith only [le_max_right (2*ρwork) degree, hd]
  have hExtraDegreeBound : extraDegree ≤ ε.val⁻¹ := by
    simp only [ε, inv_inv]
    linarith only [le_max_right (2*ρwork) degree, show extraDegree ≤ degree from le_max_left ..]
  let capCore := min (min capVac capUV) (min capShell (min capField capGaussian))
  let frameSpec := physicalT3_nativeFrame_uniform_on_member_of_separation support H hSupport hH
  let signedSpec := @physicalT3_uvFieldWindow_derivativeSignedLimits_on_member
    lastMode_commonF54SamplingKernel ε support pr H hSupport hpr hH
  let capOutput := (min 1 (pr / 96) / exteriorRate)^2
  have hCapOutput : 0 < capOutput := pow_pos (div_pos (lt_min one_pos (by positivity)) hExterior) _
  let capReceiving := min (min capReceive (Classical.choose frameSpec))
    (min (Classical.choose signedSpec) (min capCorr (min 1 capOutput)))
  have hCapReceiving : 0 < capReceiving := lt_min
    (lt_min hCapReceive (Classical.choose_spec frameSpec).1)
    (lt_min (Classical.choose_spec signedSpec).1 (lt_min hCapCorr (lt_min one_pos hCapOutput)))
  let nativeSpec := physicalTorusUVNativeBudgets_of_supportBound support hSupport
  let jetSpec := physicalTorusUVJetFactors_of_supportBound support hSupport
  let capLongNative := min (Classical.choose nativeSpec) (Classical.choose jetSpec)
  have hCapLongNative : 0 < capLongNative :=
    lt_min (Classical.choose_spec nativeSpec).1 (Classical.choose_spec jetSpec).1
  let stencilSpec := physicalVacuumTorusStencil_selectCap_of_supportBound (lo := lo)
    (η := pr / 16) hSupport hH hlo (by positivity)
  let capPrefix := min (Classical.choose vacuumSpec)
    (min (Classical.choose referenceSpec) capSampled)
  let capStopped := min capPrefix (Classical.choose stencilSpec)
  have hCapStopped : 0 < capStopped := lt_min
    (lt_min (Classical.choose_spec vacuumSpec).1 (lt_min hCapReference hCapSampled))
    (Classical.choose_spec stencilSpec).1
  let reserveDen := 8 * Real.exp 4 * ρ * (4 * extBound) + 1
  let capLongReserve := 2 * ((pr / 8) / reserveDen) ^ 2
  have hCapLongReserve : 0 < capLongReserve := by
    dsimp only [capLongReserve, reserveDen]
    positivity
  let capNative := min (min capCore capReceiving) (min capLongNative (min capStopped capLongReserve))
  have hCapCore : 0 < capCore :=
    lt_min (lt_min hCapVac hCapUV) (lt_min hCapShell (lt_min hCapField hCapGaussian))
  have hRoot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hcPlRate : κwork * Real.sqrt 2 + cPl ≤ exteriorRate := by
    have h1 := mul_le_mul_of_nonneg_left hRoot hκwork.le
    have h2 : cPl ≤ exteriorRate/2 := min_le_left ..
    nlinarith only [h1, h2, hWorkExterior, hExterior]
  have hcPlOut : κwork + 2 * cPl ≤ κ₁ := by
    have h2 : cPl ≤ κ₁/4 := min_le_right ..
    linarith only [h2, hWork₁]
  obtain ⟨capMem, hCapMem, hMem⟩ := hChart (p := pr) (rate := exteriorRate)
    (extBound := extBound) (ρ := ρ) (κ := κwork) (c := cPl) hpr (by linarith only [hρ])
    hκwork.le hcPl.le hcPlRate hcPlOut hpressure
  let capFor := uvSectionS8JointMemberShortCap sp ⟨H, hH⟩ rateArg
  obtain ⟨capScale, capB, hReserveCaps⟩ :=
    s8_reserveCaps W support exteriorRate pr extBound cRecv hSupport hExterior hpr hExtBound hcRecv ε
      hCapLine hκline hCiLine hLine
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  let capPrincipal := principalScaleCap sp ⟨extBound, hExtBound⟩ ⟨pr, hpr⟩ ⟨ρ, hρpos⟩
  obtain ⟨δInv, capCorrection, _, hCapCorrection, hCorrectionAt⟩ :=
    hCorrection ε (cPoint' := CpointRes') hρpos hCintRes' hCgramRes' hGram' hGram
  obtain ⟨capCov, hCapCov, hChoosePacking⟩ := hShortPacking ε
  let weight := ρ * max 1 (2 * Fintype.card JetLeg * extBound)
  have hWeight : 0 < weight := mul_pos hρpos (zero_lt_one.trans_le (le_max_left _ _))
  let θ := ηShort / (2 * (4 * Real.exp 4))
  have hθ : 0 < θ := div_pos hηShort (by positivity)
  let capDegree := (θ / weight) ^ 2
  have hCapDegree : 0 < capDegree := pow_pos (div_pos hθ hWeight) _
  let capShort := min capCov (min capCorrection capDegree)
  let capOther := min (packetScale sp rateArg) (min capScale.val capPrincipal.val)
  let capSelected := min (min (min capFor.val capMem) capNative) (min capShort capOther)
  have hCapSelected : 0 < capSelected := lt_min
    (lt_min (lt_min capFor.property hCapMem)
      (lt_min (lt_min hCapCore hCapReceiving) (lt_min hCapLongNative
        (lt_min hCapStopped hCapLongReserve))))
    (lt_min (lt_min hCapCov (lt_min hCapCorrection hCapDegree))
      (lt_min (hPacketScale sp rateArg) (lt_min capScale.property capPrincipal.property)))
  let Good (C : FirstStepFamilyConstants) (s : Pos) (L : ℕ+)
      (packing : W.weights → Dimers.PlaneHoneycombMatching) : Prop :=
    ∃ M δ : ℝ, 0 < M ∧ Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) ∧
      5 * ηShort + δ * (1 + Real.log
        (1 + (8 * (1 + Real.sqrt M) / ηShort) * (3 * Real.sqrt M))) < pr / 2 ∧
      ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
        (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M) ∧
        ∀ {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum D P β),
          rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
          d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
          UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (rowRate * Real.sqrt s.val)) M ηShort
  have hGood (C : FirstStepFamilyConstants) (s : Pos) (hs : s.val ≤ capSelected) :
      ∃ L packing, Good C s L packing :=
    hChoosePacking C s
      (((hs.trans (min_le_right ..)).trans (min_le_left ..)).trans (min_le_left ..))
  let scaleSelected := min capB.val (packetB ⟨support, hSupport⟩ rateArg)
  have hScaleSelected : 0 < scaleSelected :=
    lt_min capB.property (hPacketB ⟨support, hSupport⟩ rateArg)
  let stopCap := stoppedScale sp ⟨pr, hpr⟩
  let uvSpec := physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports_uniformE_explicitRate
    F W ε hexistence hparity hSupport hlo hpr hpressure
  let vacSpec := physicalT3_nativeUVVacuum_on_member F.D hexistence hparity W hSupport hH hlo
  let kineticSpec := physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound
    support H lo (2 * lo) hSupport hH hlo
  let berezinSpec := physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound support hSupport
  let windingSpec := physicalT3_uvSmoothAlternatingWindingAt_on_alignedMember_of_caps
    F.D W hexistence hparity hSupport hH hlo hExtBound ρW.property
  let lengthSpec := physicalFieldBarePlanarSmoothChart_lengthMass_of_memberCaps
    F.D W hexistence hparity hSupport hExtBound ρW.property
  let comparisonCap := min uvSpec.choose (min vacSpec.choose (min kineticSpec.choose
    (min berezinSpec.choose (min windingSpec.choose lengthSpec.choose))))
  have hComparisonCap : 0 < comparisonCap := lt_min uvSpec.choose_spec.1
    (lt_min vacSpec.choose_spec.1 (lt_min kineticSpec.choose_spec.choose_spec.choose_spec.1 (lt_min berezinSpec.choose_spec.choose_spec.1
      (lt_min windingSpec.choose_spec.1 lengthSpec.choose_spec.1))))
  let extraScale := min (extension.scale sp rateArg).val stopCap.val
  obtain ⟨s, b, P, hGoodAt, hsBoth, hbBoth, hMass, hExp, hsZero, hbZero, hFast, hEnvelope, hRow,
      pressure, a, σ, Bmark, qmark, haEq, hOuter, hSpatial, hσ, _, hBmark, hqmark, hMarked⟩ :=
    hSelect ε (min capSelected (min extraScale comparisonCap)) (min scaleSelected extension.parameter.val)
      (lt_min hCapSelected (lt_min (lt_min (extension.scale sp rateArg).property stopCap.property)
        hComparisonCap))
      (lt_min hScaleSelected extension.parameter.property) Good
      (fun C s hs => hGood C s (hs.trans (min_le_left ..)))
  have ha : exteriorRate * Real.sqrt s.val ≤ a.val := haEq.ge
  have hs : s.val ≤ capSelected := hsBoth.trans (min_le_left ..)
  have hsExtraScale : s.val ≤ extraScale :=
    (hsBoth.trans (min_le_right ..)).trans (min_le_left ..)
  have hsComparison : s.val ≤ comparisonCap :=
    (hsBoth.trans (min_le_right ..)).trans (min_le_right ..)
  have hsExtra : s.val ≤ (extension.scale sp rateArg).val :=
    hsExtraScale.trans (min_le_left ..)
  have hsStopCap : s.val ≤ stopCap.val := hsExtraScale.trans (min_le_right ..)
  have hbSelected : b ≤ scaleSelected := hbBoth.trans (min_le_left ..)
  have hsNative : s.val ≤ capNative := (hs.trans (min_le_left ..)).trans (min_le_right ..)
  have hsLongNative : s.val ≤ capLongNative :=
    (hsNative.trans (min_le_right ..)).trans (min_le_left ..)
  have hsStoppedAndReserve : s.val ≤ min capStopped capLongReserve :=
    (hsNative.trans (min_le_right ..)).trans (min_le_right ..)
  have hsStopped : s.val ≤ capStopped := hsStoppedAndReserve.trans (min_le_left ..)
  have hsCore : s.val ≤ capCore := (hsNative.trans (min_le_left ..)).trans (min_le_left ..)
  have hsReceiving : s.val ≤ capReceiving := (hsNative.trans (min_le_left ..)).trans (min_le_right ..)
  have hMarkedAll : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
      (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i)
        sites y) a c 0 ≤ ENNReal.ofReal (coefficientRgMovingScale Bmark qmark β) := by
    filter_upwards [hMarked] with β hMarkedβ
    intro hβ ξ i y sites Q c
    obtain ⟨hβ', hMarkedβ⟩ := hMarkedβ
    have hMark := (hMarkedβ ξ i y sites).1 0 (by positivity)
    have hOrder : Weak51.s8TunedComparisonPressureOrder = s8MarkedSeedInversePackingOccurrenceOrder := rfl
    rw [hOrder] at hMark
    simpa only [Q, c, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using hMark
  have hsFor : s.val ≤ capFor.val :=
    ((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_left ..)
  have hsMem : s.val ≤ capMem :=
    ((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_right ..)
  have hsShort : s.val ≤ capShort := (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hsOther : s.val ≤ capOther := (hs.trans (min_le_right ..)).trans (min_le_right ..)
  have hsPacket : s.val ≤ packetScale ⟨support, hSupport⟩ rateArg :=
    hsOther.trans (min_le_left ..)
  have hbPacket : b ≤ packetB ⟨support, hSupport⟩ rateArg :=
    hbSelected.trans (min_le_right ..)
  obtain ⟨hbOne, hbReceiver, _, hA, hAnalyticReserves⟩ := hReserveCaps P
    ((hsOther.trans (min_le_right ..)).trans (min_le_left ..))
    (hbSelected.trans (min_le_left ..)) hMass hExp
  obtain ⟨t, aE, cm, ht, haE, hcm, hChartRadius, hAt⟩ := hMem P hsMem hMass hExp
  obtain ⟨K₄, M₄, hK₄, hM₄, hMatch⟩ :=
    hPacketMember ⟨support, hSupport⟩ rateArg s b P hsPacket hbPacket ε pressure a
      hPacketDegreeBound ha Bmark qmark hBmark hqmark hMarkedAll
  have hHalf : ε.val ≤ 1 / 2 := by
    have hd : (2 : ℝ) ≤ ε.val⁻¹ := hSelectorDegreeBound
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) ε.property.1] at hd
    simpa only [one_div] using hd
  let Cd : Pos := ⟨K₄ * Bmark, by positivity⟩
  let cdCut := min F.D.c₀ ((3 * pr / 32) * F.D.c₀)
  have hcdCut : 0 < cdCut := lt_min F.D.c₀_pos (by positivity [F.D.c₀_pos])
  let cd : Pos := ⟨min (min qmark cm) cdCut, lt_min (lt_min hqmark hcm) hcdCut⟩
  have hcdMark : cd.val ≤ qmark := (min_le_left ..).trans (min_le_left ..)
  have hcdChart : cd.val ≤ cm := (min_le_left ..).trans (min_le_right ..)
  have hcdCutLe : cd.val ≤ cdCut := min_le_right ..
  let S₀ : S8Selection F W :=
    { support := ⟨support, hSupport⟩
      floorRate := rateArg
      s := s
      κ := ⟨κ, hκ⟩
      decay := ⟨cPl, hcPl⟩
      radius := ⟨t, ht⟩
      amp := ⟨aE, haE⟩
      cm := ⟨cm, hcm⟩
      A := a
      H := ⟨H, hH⟩
      Cd := Cd
      cd := cd
      ρ := ρ
      b := b
      Y := M₄
      P := P
      ε := ε
      pressure := pressure
      half := hHalf
      scaleCap := hsFor.trans (min_le_left ..)
      longNativeChartCaps := ⟨hsLongNative.trans (min_le_left ..), hsLongNative.trans (min_le_right ..)⟩
      star := hbOne
      rho := hρ
      shape := hShape
      cdCap := hcdChart
      yNonneg := hM₄
      ratio := hChartRadius
      chart := fun hC hc hcm' hY => by
        change UVPlaneChartMassAt F.D P (κ + space) cPl ρ t aE _ _ _
        rw [hWork]
        exact hAt hC hc hcm' hY }
  have hMarkedScaled : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
        (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
          (P.packing i) sites y) a S₀.markDegree 0 ≤
            ENNReal.ofReal (coefficientRgMovingScale Cd cd β) := by
    filter_upwards [hMarkedAll, eventually_ge_atTop (0 : ℝ)] with β hMark hβ₀
    intro hβ ξ i y sites Q
    have hCdLe : Bmark ≤ Cd.val := le_mul_of_one_le_left hBmark.le hK₄
    refine (hMark hβ ξ i y sites).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [coefficientRgMovingScale]
    have hPower : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
    exact mul_le_mul hCdLe (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hcdMark hPower])) (Real.exp_pos _).le Cd.property.le
  obtain ⟨Y, hY, hExtension⟩ :=
    extension.certify S₀ hsExtra (hbBoth.trans (min_le_right ..))
      hExtraDegreeBound ha hFast hEnvelope hRow hMarkedScaled
  have hYpos : 0 ≤ Y := hM₄.trans hY
  let S : S8Selection F W := { S₀ with Y := Y, yNonneg := hYpos }
  have hComparison (hW : Nonempty W.weights) :
      S8SelectedExplicitComparisonCaps S hexistence hparity ⟨pr, hpr⟩ hlo hExtBound ρW.property hpressure := by
    have huv := hsComparison.trans (min_le_left ..)
    have hvac := hsComparison.trans (min_le_right ..)
    have hkin := hvac.trans (min_le_right ..)
    have hber := hkin.trans (min_le_right ..)
    have hwind := hber.trans (min_le_right ..)
    exact ⟨huv, hOuter hW, hSpatial hW, hvac.trans (min_le_left ..),
      hkin.trans (min_le_left ..), hber.trans (min_le_left ..),
      hwind.trans (min_le_left ..), hwind.trans (min_le_right ..), hMass, hρW⟩
  have hExtended : extension.Result S := hExtension hYpos
  have hPositiveMarked : S8SelectedPositiveMarkedRadius S := by
    refine ⟨σ, ENNReal.ofReal (Bmark * (1 + (σ : ℝ))), hσ, ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hMarked, eventually_ge_atTop (0 : ℝ)] with β hMark hβ
    intro Nseed x
    obtain ⟨_, hMark⟩ := hMark
    have hAt := (hMark x.ξ x.i x.y x.sites).1 σ le_rfl
    rw [show Weak51.s8TunedComparisonPressureOrder = s8MarkedSeedInversePackingOccurrenceOrder from rfl] at hAt
    exact hAt.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hqmark.le) (Real.rpow_nonneg hβ _))) le_rfl)
      hBmark.le))
  have hMarkedSeed : S8SelectedMarkedSeed S := by
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [hMarked, eventually_ge_atTop (0 : ℝ)] with β hMark hβ₀
    intro hβ ξ i y sites Q ρ hρ
    have hAt := (hMark.2 ξ i y sites).1 ρ hρ
    rw [show Weak51.s8TunedComparisonPressureOrder = s8MarkedSeedInversePackingOccurrenceOrder from rfl] at hAt
    refine hAt.trans (ENNReal.ofReal_le_ofReal ?_)
    have hCdLe : Bmark ≤ Cd.val := le_mul_of_one_le_left hBmark.le hK₄
    have hExpLe : Real.exp (-qmark * Real.rpow β (2/5)) ≤
        Real.exp (-cd.val * Real.rpow β (2/5)) := by
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hcdMark) (Real.rpow_nonneg hβ₀ _))
    change Bmark * (Real.exp (-qmark * Real.rpow β (2/5)) + (ρ : ℝ)) ≤
      coefficientRgMovingScale Cd cd β + Cd.val * (ρ : ℝ)
    rw [mul_add]
    exact add_le_add
      (mul_le_mul hCdLe hExpLe (Real.exp_nonneg _) Cd.property.le)
      (mul_le_mul_of_nonneg_right hCdLe (NNReal.coe_nonneg ρ))
  have hPointNorm {β : ℝ} {y : DressedSourceParameter s.val b}
      (hy : ‖y.val‖ ≤ M₄ * coefficientRgMovingScale Cd cd β) :
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale Cd cd β :=
    hy.trans (mul_le_mul_of_nonneg_right hY (by unfold coefficientRgMovingScale; positivity))
  have haLongEq : aLong = (8 * Real.sqrt 3 * H) * κ := by
    dsimp only [aLong, Dlong, κ]
    ring
  have hChartRate : κ * Real.sqrt (48 * H ^ 2) ≤ aLong / 2 := by
    have hroot : Real.sqrt (48 * H ^ 2) = 4 * Real.sqrt 3 * H := by
      rw [show (48 : ℝ) * H ^ 2 = 3 * (4 * H) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    rw [hroot, haLongEq]
    ring_nf
    rfl
  have hRateEq : aLong / (2 * Real.sqrt (24 * H)) =
      (aLong / 2) * Real.sqrt (1 / (24 * H)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  have hLongPos : 0 < aLong := by dsimp only [aLong]; positivity
  have hShortRate : 6 * aLong ≤ bRate := by
    have h := hLongShell.trans ((min_le_left ..).trans (min_le_right ..) :
      κprincipal ≤ bRate / 2)
    linarith only [h]
  have hPrincipalRate : 3 * aLong ≤ (principalShellRate sp).val :=
    hLongShell.trans ((min_le_left ..).trans (min_le_left ..))
  have hRowScale : aLong * Real.sqrt (s.val / 2) ≤ aLong * Real.sqrt s.val :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (half_le_self s.property.le)) hLongPos.le
  have hθAt : ρ * Real.sqrt (s.val / 2) *
      max 1 (2 * Fintype.card JetLeg * P.C.externalMass) ≤ θ := by
    have hsc : s.val ≤ capDegree :=
      (hsShort.trans (min_le_right ..)).trans (min_le_right ..)
    have hRoot : Real.sqrt (s.val / 2) ≤ θ / weight :=
      (Real.sqrt_le_sqrt (half_le_self s.property.le)).trans
        ((Real.sqrt_le_sqrt hsc).trans_eq (Real.sqrt_sq (div_nonneg hθ.le hWeight.le)))
    calc
      _ ≤ weight * Real.sqrt (s.val / 2) := by
        dsimp [weight]
        rw [mul_right_comm]
        gcongr
      _ ≤ weight * (θ / weight) := mul_le_mul_of_nonneg_left hRoot hWeight.le
      _ = θ := by rw [mul_comm, div_mul_cancel₀ _ hWeight.ne']
  obtain ⟨M, δ, hM, hPackingAt, hMargin, hAt⟩ := hGoodAt
  obtain ⟨hInvAt, hCovAt⟩ := hAt P rfl
  obtain ⟨hCapsAt, hAnalyticAt⟩ := hCorrectionAt P
    ((hsShort.trans (min_le_right ..)).trans (min_le_left ..)) hbOne
  have hShort : S8SelectedShortCaps S aLong pr := by
    as_aux_lemma =>
      refine ⟨hLongPos, hsFor, hChartRate,
        ⟨hcdCutLe.trans (min_le_left ..), hcdCutLe.trans (min_le_right ..)⟩,
        hpr, hpressure, ?_, hθAt, ?_,
        ⟨bRate, cInt, shortGram, δInv, CintRes', CgramRes', CpointRes', hShortRate,
          hCintRes'.le, hCapsAt, hAnalyticAt cd.property⟩⟩
      · intro i
        exact (mul_le_mul_of_nonneg_right hLongExt (Real.sqrt_nonneg _)).trans (hExp i).1
      · refine ⟨M, δ, _, lo, hM, hPackingAt, hMargin, ?_, hInvAt, hCovAt⟩
        intro i
        apply le_min
        · have hle : aLong ≤ exteriorRate := by linarith only [hLongExt, hLongPos]
          exact hRowScale.trans ((mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans
            (hExp i).2)
        · have hle : aLong ≤ rowRate := by
            have h := hLongShell.trans (min_le_right .. : κprincipal ≤ rowRate)
            linarith only [h, hLongPos]
          exact hRowScale.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  obtain ⟨Mline, hMline, hLineAt⟩ := hAnalyticReserves
  have hmargin : pr / 4 - pr / 16 - 2 * (pr / 32) = pr / 8 := by ring
  have hsReserve : s.val / 2 ≤ ((pr / 4 - pr / 16 - 2 * (pr / 32)) / reserveDen) ^ 2 := by
    rw [hmargin]
    have hsCap := hsStoppedAndReserve.trans (min_le_right capStopped capLongReserve)
    change s.val ≤ 2 * ((pr / 8) / reserveDen) ^ 2 at hsCap
    linarith only [hsCap]
  have hLongReserve := uvGeneralDegree_reserve_of_scale_le
    (η := pr / 16) (v := pr / 32) (rate := pr / 4) (ρ := ρ) (G := 4 * extBound)
    (s := s.val / 2) hρpos.le (mul_nonneg (by norm_num) hExtBound.le)
    (div_nonneg s.property.le (by norm_num)) (by linarith only [hpr]) hsReserve
  have hNativeCaps : S8SelectedLongNativeCaps S pr := by
    have hFast : Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ min κline exteriorRate := by
      apply le_min
      · exact hFastNative.trans ((min_le_left ..).trans (min_le_right ..))
      · have hQuarter : Real.rpow 2 (1 / 4 : ℝ) ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by norm_num)
        exact (mul_le_mul_of_nonneg_right hQuarter hLongPos.le).trans hLongExt
    refine ⟨?_, fun i => ⟨(hExp i).1, (hExp i).2⟩,
      ⟨Mline, min κline exteriorRate, CiLine, CgLine, cRecv, extBound, hExtBound,
      hMass, hLongReserve, hMline, lt_min hκline hExterior, hCiLine, hCgLine, hcRecv, le_max_right ..,
      hbReceiver, ?_, min_le_right .., fun i z => ⟨hA i z, hLineAt i z⟩⟩⟩
    · rw [← show aLong = 8 * Real.sqrt 3 * S.H.val * S.κ.val from haLongEq]
      exact hFastNative.trans (min_le_right ..)
    · rw [← show aLong = 8 * Real.sqrt 3 * S.H.val * S.κ.val from haLongEq]
      exact hFast
  refine ⟨S, ⟨capSelected, hCapSelected⟩, aLong, pr, extBound,
    hpr, hExtBound, hpressure, haEq, hExtended, hPositiveMarked, hMarkedSeed, hsStopCap, hNativeCaps,
    hShort, hs, fun _ => (((min_le_right ..).trans (min_le_right ..)).trans
      (min_le_right ..)).trans (min_le_right ..),
    hLongPos, hPrincipalRate, hChartRate, hRateEq,
    hcdCutLe.trans (min_le_left ..), hcdCutLe.trans (min_le_right ..), rfl, hMass, ?_, ?_, ?_⟩
  · intro i
    have hLongRow : aLong ≤ exteriorRate := by
      have hpos : 0 ≤ aLong := by dsimp only [aLong]; positivity
      change 3 * aLong ≤ exteriorRate at hLongExt
      linarith only [hLongExt, hpos]
    have hhalf : Real.sqrt (s.val / 2) ≤ Real.sqrt s.val :=
      Real.sqrt_le_sqrt (half_le_self s.property.le)
    exact ⟨(mul_le_mul_of_nonneg_right hLongExt (Real.sqrt_nonneg _)).trans (hExp i).1,
      (mul_le_mul hLongRow hhalf (Real.sqrt_nonneg _) hExterior.le).trans (hExp i).2⟩
  · refine ⟨⟨lo, I, c₁, cΓ, hlo, hI, hInvCap, hc₁, hcΓ, ?_, ?_, ?_⟩,
      ⟨packetC₀ sp rateArg, hPacketC₀ sp rateArg, ?_⟩⟩

    · have hsReceive : s.val ≤ capReceive :=
        (hsReceiving.trans (min_le_left ..)).trans (min_le_left ..)
      have hsPrefix : s.val ≤ capPrefix := hsStopped.trans (min_le_left ..)
      refine S8SelectedStoppedPreflight.of_legacy
        ⟨hsReceive, hsPrefix.trans (min_le_left ..),
          (hsPrefix.trans (min_le_right ..)).trans (min_le_left ..), ?_, ?_⟩
        (hsStopped.trans (min_le_right ..)) ⟨extBound, hExtBound, hMass, hLongReserve⟩
      · have hκCorrLe : κwork ≤ κCorr :=
          (hWorkBase.trans (min_le_right ..)).trans (min_le_right ..)
        have hsCorr : s.val ≤ capCorr :=
          ((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
        refine ⟨a.val / 2, CiCorr, CgCorr, by positivity [a.property], hCiCorr, hCgCorr,
          ?_, ?_, ?_, ?_⟩
        · change 4 * κ * Real.sqrt s.val + a.val / 2 ≤ a.val
          have hw := mul_le_mul_of_nonneg_right hWorkExterior (Real.sqrt_nonneg s.val)
          dsimp only [κ]
          nlinarith only [hw, ha, a.property]
        · change ρ ≤ ε.val⁻¹
          simp only [ε, inv_inv]
          have hWide := le_max_left (2 * ρwork) degree
          dsimp only [ρwork] at hWide
          linarith only [hWide, hρ]
        · change (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt CgCorr / ρ) ≤ 1
          have h : 4 * (Real.sqrt CgCorr / ρ) ≤ 1 / 4 := by
            rw [← mul_div_assoc, div_le_iff₀ hρpos]
            linarith only [hCorrGram]
          linarith only [nativeSeed_baseReserve, h]
        · intro i y
          obtain ⟨⟨⟨control⟩, _⟩, _⟩ := hCorr i.val (P.fast i) rfl (P.support_eq i).le
            (show (P.fast i).s₀.val ≤ capCorr from hsCorr) y (P.O i y) (P.chart i y)
          have heq : 2 * κ = κwork := by dsimp only [κ]; ring
          exact ⟨by simpa only [S, S₀, heq] using
            control.shrinkSpatialExponent hκwork.le hκCorrLe⟩
      · have hsSampled : s.val ≤ capSampled :=
          (hsPrefix.trans (min_le_right ..)).trans (min_le_right ..)
        refine ⟨Ccmp, capSampled, eSampled, κSampled, hCapSampled, hsSampled, heSampled,
          hCcmpκ.le.trans (min_le_left ..), hCcmpρ, ?_, hCcmp, ?_⟩
        · have hκ' : Ccmp.κ ≤ κSampled / 2 :=
            hCcmpκ.le.trans ((min_le_right ..).trans (min_le_right ..))
          exact (mul_le_mul_of_nonneg_right hRoot Ccmp.κ_pos.le).trans (by linarith)
        · intro i y D D' z hz0 hz j
          rw [hCcmp₁]
          exact (hSampled W s b P hsSampled i y z hz0 hz j).gram_mono (hgPhysical.trans hCost)
    · intro Buv rate C r hBuv hRate hC hr
      have hCd : 0 < Cd.val := Cd.property
      have hcd : 0 < cd.val := cd.property
      let η := min ηShell ηField
      have hη : 0 < η := lt_min hηShell hηField
      have hWorkVac : κwork ≤ κVac := (hWorkCore.trans (min_le_left ..)).trans (min_le_left ..)
      have hWorkBase : κwork ≤ κBase := (hWorkCore.trans (min_le_right ..)).trans (min_le_left ..)
      have hWorkShell : κwork ≤ κShell/2 := (hWorkCore.trans (min_le_right ..)).trans (min_le_right ..)
      have hWorkUV : κwork ≤ κUV/4 := (hWork0.trans (min_le_right ..)).trans (min_le_left ..)
      have hsReceive : s.val ≤ capReceive :=
        (hsReceiving.trans (min_le_left ..)).trans (min_le_left ..)
      have hsVac : s.val ≤ capVac := (hsCore.trans (min_le_left ..)).trans (min_le_left ..)
      have hsUV : s.val ≤ capUV := (hsCore.trans (min_le_left ..)).trans (min_le_right ..)
      have hsShell : s.val ≤ capShell := (hsCore.trans (min_le_right ..)).trans (min_le_left ..)
      have hsField : s.val ≤ capField :=
        ((hsCore.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
      have hsGaussian : s.val ≤ capGaussian :=
        ((hsCore.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
      have hρwork : 1 ≤ ρwork := by dsimp only [ρwork]; linarith only [hρ]
      have hρmono : ρ ≤ ρwork := by dsimp only [ρwork]; linarith only [hρ]
      have hGram : 4*(Real.sqrt cg/ρwork) ≤ 1/4 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
        have hWeak := mul_nonneg (by positivity : 0 ≤ 16*Ltrim) (Real.sqrt_nonneg cg)
        nlinarith only [hTrimGram.trans hρmono, hWeak]
      have hGap : (2 : ℝ)^(-(15/16 : ℝ)) + Ltrim*(Real.sqrt cg/ρwork)^2 ≤ 7/8 := by
        have hLinear : (2 : ℝ)^(-(15/16 : ℝ)) ≤ (2 : ℝ)^(-(1/2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        let x := Real.sqrt cg/ρwork
        have hx : 0 ≤ x := by positivity
        have hx₁ : x ≤ 1 := by dsimp only [x]; linarith only [hGram]
        have hLx : Ltrim*x ≤ 1/16 := by
          dsimp only [x]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
          nlinarith only [hTrimGram.trans hρmono, Real.sqrt_nonneg cg]
        have hSquare : Ltrim*x^2 ≤ 1/16 := calc
          _ = (Ltrim*x)*x := by ring
          _ ≤ Ltrim*x*1 := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hLtrim hx)
          _ ≤ 1/16 := by simpa using hLx
        linarith only [hSquare, hLinear, nativeSeed_baseReserve]
      obtain ⟨cap, Cinput, Ctrim, hCap, hInput, hTrim, hNorm⟩ :=
        hNorm hρwork hci hcg hGram (by simpa only [Ltrim] using hGap)
      obtain ⟨dBase, hdBase, hBase⟩ := hBase κwork hκwork hWorkBase hρwork hη.le hεHist hGram
      have hWideρ : 2*ρwork ≤ ε.val⁻¹ := by
        simp only [ε, inv_inv]
        linarith only [le_max_left (2*ρwork) degree]
      have hUVGram : 4*(Real.sqrt cΓUV/(2*ρwork)) ≤ 1/4 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρwork)]
        linarith only [hUVGramBound.trans hρmono, hρwork]
      let κWide := 2*(Real.sqrt 2*κwork)
      have hκWide : 0 < κWide := by dsimp only [κWide]; positivity
      have hκWideLe : κWide ≤ 4*κwork := by
        dsimp only [κWide]
        nlinarith only [mul_le_mul_of_nonneg_right hRoot hκwork.le]
      have hUVSpace : 2*κWide*Real.sqrt s.val < a.val := by
        have h := mul_le_mul_of_nonneg_right hWorkExterior (Real.sqrt_nonneg s.val)
        have hw := mul_le_mul_of_nonneg_right hκWideLe (Real.sqrt_nonneg s.val)
        have hp : 0 < exteriorRate*Real.sqrt s.val := mul_pos hExterior (Real.sqrt_pos.2 s.property)
        nlinarith only [h, hw, ha, hp]
      obtain ⟨Bseed, hSeed, hCold⟩ :=
        hCold P hsUV ε a κWide (2*ρwork) Cd cd Y hκWide
          (hκWideLe.trans (by linarith only [hWorkUV])) hUVSpace (by positivity) hWideρ
          (by linarith only [nativeSeed_baseReserve, hUVGram]) hCd hcd hYpos
      let Btrim := 1 + Ctrim*Bseed + (6*ρwork^2+ρwork^4)*(2*C)
      have hBtrim : 0 < Btrim := by dsimp only [Btrim]; positivity
      let M := Bseed + (6*ρwork^2+ρwork^4)*(2*C) + Btrim
      have hM : 0 ≤ M := by dsimp only [M]; positivity
      obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, hProvider⟩ :=
        hProvider P hsVac hsZero hbZero κ ρ space M Buv rate hκ hρ hSpace
          (by rw [hWork]; exact hWorkVac) hM hBuv hRate hVacGram hGridGram Cd cd hCd hcd
      refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu,
        hCq, hK, hL, ?_⟩
      have hReceive := hReceive P hsReceive hκ.le hρpos Buv rate
      let Bbase := 1 + Bseed + 2*C
      have hBbase : 0 < Bbase := by dsimp only [Bbase]; positivity
      have hDecay := firstBulkRate_tendsto_zero Cd cd hcd
      have hShellBudget : κwork ≤ κShell := by linarith only [hWorkShell, hκShell]
      filter_upwards [hProvider, hReceive, hCold, hMarkedScaled,
        hDecay.eventually_le_const (div_pos hCap hBtrim),
        hDecay.eventually_le_const (div_pos (show 0 < (6*ρwork^2+ρwork^4)*εHist by positivity) hBtrim),
        hDecay.eventually_le_const (div_pos hcg (show 0 < ci*(Cinput*Bseed) by positivity)),
        hDecay.eventually_le_const (div_pos hdBase hBbase),
        hDecay.eventually_le_const (lt_min one_pos (div_pos hη (show 0 < C+1 by positivity)))]
        with β hProvider hReceive hCold hMarkedScaled hCapδ hεδ hSmallδ hBaseδ hRatioδ
      intro Fβ hβ Nseed
      have hδ : 0 < coefficientRgMovingScale Cd cd β := mul_pos hCd (Real.exp_pos _)
      obtain ⟨Nuv, hReceive⟩ := hReceive hβ _ hδ
      obtain ⟨N₀, hN₀, hProvider⟩ := hProvider hβ (max Nseed Nuv)
      refine ⟨N₀, (le_max_left ..).trans hN₀, ?_⟩
      intro ξ i y sites hy
      let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
      let δ := coefficientRgMovingScale Cd cd β
      have hColdMark := hMarkedScaled hβ ξ i y sites
      obtain ⟨hw, hWide⟩ := hCold Q i y sites hy hColdMark
      refine ⟨hw, ?_⟩
      intro hMatched hWindows
      unfold S8NativeComparisonAt
      dsimp only
      let A₀ := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A₀
      let V : JetKernel A₀.shell.p := s8NativeKernel hβ ξ i y sites hw
      let u := PhysicalT2BulkHistory.state A₀ V
      let source : PosWord → Raw := fun _ => 0
      have shell (j : ℕ) (hIn : IncomingBudget A₀ V source κwork ρwork ci cg η εHist j) :
          BulkShellControlAt A₀ V κwork ci cg cP j := by
        have hLines := hShell P hsShell i y V j κwork hκwork.le hShellBudget
          (fun k => (hIn.1 k).1.trans (min_le_left ..))
        have hRows := hField W s b P hsField i y j V
          (fun k => ⟨(hIn.1 k).1.trans (min_le_right ..), (hIn.1 k).2⟩)
        exact ⟨hLines.1, hLines.2, hRows.1, hRows.2⟩
      have hHistory : IncomingHistoryControls A₀ V source κwork ρwork ci cg cP η εHist :=
        s8IncomingHistoryControls A₀ V (min_le_right ..) (by linarith only [hηFieldSmall]) shell
          (fun G j => hGaussian W s b P hsGaussian i y G j V)
      have hShellWide : SourceRGShellBounds D 0 (Real.sqrt 2*κwork) ci cg (PhysicalT2BulkHistory.shells A₀ V 0) :=
        (hShell P hsShell i y V 0 (Real.sqrt 2*κwork) (by positivity)
          (by nlinarith only [mul_le_mul_of_nonneg_right hRoot hκwork.le, hWorkShell])
          (fun _ => by change ‖(0 : ℂ)‖ ≤ ηShell; simpa only [norm_zero] using hηShell.le)).1
      obtain ⟨κFlow, ρFlow, flow, hCausal, hReal, hSame, hBounds, hFlowδ⟩ := hMatched
      obtain ⟨hRatio, hSmall, hBaseLocal, hBaseSeed, hLocalTrim, hSeedTrim⟩ :=
        s8MatchedNormBounds (ρ := ρwork) hC hδ hSeed.le hTrim.le hci hcg hInput
          flow.dBeta_pos.le hFlowδ hSmallδ hSeed hRatioδ
      have hBaseWide := hWide.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBaseSeed hδ.le))
      have hBaseInput : ∀ j ≤ 1, IncomingBudget A₀ V source κwork ρwork ci cg η εHist j :=
        hBase (x := Bbase*δ) (mul_pos hBbase hδ) ((le_div_iff₀' hBbase).mp hBaseδ)
          A₀ V source cP flow hCausal hReal hSame hBounds hr hBaseLocal hRatio hHistory hShellWide
          hBaseWide (fun _ hm typ => nativeSeed_zeroSourceInput_summable A₀ V κwork ρwork _ hm typ)
      have hInput := hNorm hδ hSeed.le hBtrim hC hr
        ((le_div_iff₀' hBtrim).mp hCapδ) ((le_div_iff₀' hBtrim).mp hεδ)
        hLocalTrim hSeedTrim hSmall A₀ V source flow hCausal hReal hSame hBounds hFlowδ hRatio
        hHistory hBaseInput hShellWide hWide
      have hκle : κ ≤ κwork := by dsimp only [κ]; linarith only [hκwork]
      have h₀ := s8FiniteAt_of_preparedNorm A₀ V hκle hρpos.le hρmono (hInput 0)
      apply hProvider ξ.val hξ i y V u (PhysicalT3ReferenceHistory.generated A₀ V)
        (by simpa only [hWork, ρwork] using hInput)
      intro T hT hSize hShapeT G hTwist
      obtain ⟨frame, hf, hyf, hWindows⟩ := hWindows hT ((le_max_left ..).trans hSize) hShapeT G hTwist
      obtain ⟨rUV, plane, row, window, hrUV, hPlane, hLimit, hBal, hRead, hMass⟩ := hWindows h₀
      exact ⟨frame, hf, hyf, hReceive ξ.val hξ Q i y hT ((le_max_right ..).trans hSize)
        hShapeT G hTwist frame hf hyf rUV hrUV V u h₀ plane row window hPlane hLimit hBal hRead hMass⟩
    · have hsSampled : s.val ≤ capSampled :=
        ((hsStopped.trans (min_le_left ..)).trans (min_le_right ..)).trans (min_le_right ..)
      refine ⟨Ccmp, hSelectedDegree, (le_max_right ..).trans hDegreeFloor,
        hComparison, capSampled, eSampled, κSampled, gSampled, hCapSampled, hsSampled, heSampled,
        hCcmpκ.le.trans (min_le_left ..), hCcmpρ, ?_, hCcmp, hgSampled, ?_, ?_, ?_⟩
      · have hκ' : Ccmp.κ ≤ κSampled / 2 :=
          hCcmpκ.le.trans ((min_le_right ..).trans (min_le_right ..))
        exact (mul_le_mul_of_nonneg_right hRoot Ccmp.κ_pos.le).trans (by linarith)
      · change lastMode_physicalShellGramCost H I lo Ccmp.c₁ gSampled ≤ Ccmp.cΓ
        rw [hCcmp₁]
        exact hCost
      · change 50 * Real.sqrt (lastMode_physicalShellGramCost H I lo Ccmp.c₁ gSampled) ≤ Ccmp.ρ
        rw [hCcmp₁]
        exact hDegree
      · intro i y D D' z hz0 hz j
        rw [hCcmp₁]
        exact hSampled W s b P hsSampled i y z hz0 hz j
    · have hExact : S8SelectedCausalMatchExactScale S (packetC₀ sp rateArg) := by
        filter_upwards [hMatch Cd.val cd.val le_rfl cd.property hcdMark] with β hβ
        intro hRange ξ i sites
        obtain ⟨y, hy, hw, hMatched⟩ := hβ hRange ξ i sites
        exact ⟨y, hw, hPointNorm hy, hMatched⟩
      refine ⟨?_, hExact⟩
      filter_upwards [hExact] with β hExact
      intro hRange ξ i sites
      obtain ⟨y, hw, hy, κFlow, ρFlow, flow, hCausal, hReal, hSame, hBounds, hAmp⟩ :=
        hExact hRange ξ i sites
      exact ⟨y, hw, hy, κFlow, ρFlow, flow, hCausal, hReal, hSame, hBounds, hAmp.le⟩

  · refine ⟨(hsReceiving.trans (min_le_left ..)).trans (min_le_right ..),
      (hsReceiving.trans (min_le_right ..)).trans (min_le_left ..), hsZero, hbZero,
      (((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans
        (min_le_right ..)).trans (min_le_left ..),
      ?_, ?_, ?_, ?_, hMarkedScaled⟩
    · change ρ ≤ ε.val⁻¹
      have hWideρ : 2 * ρwork ≤ ε.val⁻¹ := by
        simp only [ε, inv_inv]
        linarith only [le_max_left (2 * ρwork) degree]
      exact (show ρ ≤ 2 * ρwork by dsimp only [ρwork]; linarith only [hρ]).trans hWideρ
    · have hκCorrLe : κ ≤ κCorr := by
        have h : κwork ≤ κCorr := (hWorkBase.trans (min_le_right ..)).trans (min_le_right ..)
        dsimp only [κ]
        linarith only [h, hκwork]
      have hsCorr : s.val ≤ capCorr :=
        ((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
      refine ⟨CiCorr, CgCorr, CpCorr, hCiCorr, hCgCorr, ?_, ?_⟩
      · exact hCorrGram
      · intro i y O r g
        obtain ⟨⟨⟨control⟩, hPoint⟩, _⟩ := hCorr i.val (P.fast i) rfl (P.support_eq i).le
          (show (P.fast i).s₀.val ≤ capCorr from hsCorr) y O (P.chart i y)
        refine ⟨⟨control.shrinkSpatialExponent hκ.le hκCorrLe⟩, fun u v => ?_⟩
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκCorrLe (Real.sqrt_nonneg _)))
          (norm_nonneg _)).trans (hPoint u v)
    · change 2 * κ * Real.sqrt s.val < a.val
      have hsqrt := Real.sqrt_pos.2 s.property
      have hstrict : κwork < exteriorRate := by linarith only [hWorkExterior, hExterior]
      rw [show 2 * κ = κwork by dsimp only [κ]; ring]
      exact (mul_lt_mul_of_pos_right hstrict hsqrt).trans_le ha

    · apply comparisonReceiverAbsoluteOutput S hexistence hparity ⟨pr, hpr⟩ hpressure hOuter hSpatial
      change 2 * κ * Real.sqrt s.val < a.val
      rw [show 2 * κ = κwork by dsimp only [κ]; ring, haEq]
      exact mul_lt_mul_of_pos_right (by linarith only [hWorkExterior, hExterior])
        (Real.sqrt_pos.2 s.property)

/-- The degree floor may be fixed independently of the support and spatial weight. -/
theorem s8Selection_exists_equalChartHalves_withComparisonInverseGuardAndMarkedSeed
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (stoppedScale : Pos → Pos → Pos)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) (ρMin : Pos) (hρMin : 2 ≤ ρMin.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (selectedCap : Pos) (aLong pr extBound : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound) (hFree : ∀ i : W.weights, pr ≤ freeDimerPressure i.val),
      S.A.val = S.floorRate.val * Real.sqrt S.s.val ∧
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedMarkedSeed S ∧ S.s.val ≤ (stoppedScale S.support ⟨pr, hPr⟩).val ∧
      S8SelectedLongNativeCaps S pr ∧ S8SelectedShortCaps S aLong pr ∧
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.P.C.externalMass ≤ extBound ∧
      (∀ _i : W.weights, 3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 16 * S.support.val ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedStoppedPreflight S hexistence hparity ⟨pr, hPr⟩ lo hlo ∧
          S8SelectedNativeComparison S lo I c₁ cΓ ∧
          (∃ Cflow : JetFlowConstants, ρMin.val ≤ Cflow.ρ ∧
            50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ Cflow.ρ ∧
            (Nonempty W.weights → S8SelectedExplicitComparisonCaps S hexistence hparity
              ⟨pr, hPr⟩ hlo hExt (zero_lt_one.trans_le Cflow.rho_ge_one) hFree) ∧
            S8SelectedStoppedSampledReserveAt S lo I Cflow)) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  obtain ⟨S, cap, a, pr, E, hp, hE, hFree, hA, hExt, hMarked, hSeed, hStop, hLong, hShort,
      hs, hCap, ha, haShell, hChartRate, hRateEq, hcd, hcdp, hH, hMass, hExp,
      ⟨hComparison, C, hC, hMatch, _⟩, hReceiver⟩ :=
    s8Selection_exists_equalChartHalves_withComparisonInverseGuardAndMarkedSeedAndDegreeFloor
      F hF W hexistence hparity hbulk hBrouwer hPrinted extension stoppedScale H hShape
      (fun _ _ _ _ => ρMin.val) principalShellRate principalScaleCap
  rw [max_eq_right hρMin] at hComparison
  exact ⟨S, cap, a, pr, E, hp, hE, hFree, hA, hExt, hMarked, hSeed, hStop, hLong, hShort,
    hs, hCap, ha, haShell, hChartRate, hRateEq, hcd, hcdp, hH, hMass, hExp,
    ⟨hComparison, C, hC, hMatch⟩, hReceiver⟩

end TiltedIsing.Impl.RG.Packet3
