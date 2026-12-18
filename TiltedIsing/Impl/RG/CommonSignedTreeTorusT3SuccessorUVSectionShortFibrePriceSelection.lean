-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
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
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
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
local instance s8ShortPackingOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- The short pressure, covariance and correction bounds with the rate retained
by the joint selection. -/
structure S8SelectedShortCaps {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (a p : ℝ) : Prop where
  rate_pos : 0 < a
  scale : S.s.val ≤ (uvSectionS8JointMemberShortCap S.support S.H S.floorRate).val
  chartRate : S.κ.val * Real.sqrt (48 * S.H.val ^ 2) ≤ a / 2
  thermal : S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀
  pressure_pos : 0 < p
  pressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val
  external : ∀ _i : W.weights, 3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent
  theta : S.ρ * Real.sqrt (S.s.val / 2) * max 1 (2 * Fintype.card JetLeg * S.P.C.externalMass) ≤
    (p / 32) / (2 * (4 * Real.exp 4))
  covariance : ∃ M δ aRow lo : ℝ, 0 < M ∧
    Nonempty (UVSectionS8ShortAnchoredPacking W S.P.packingSize S.P.packing δ) ∧
    5 * (p / 32) + δ * (1 + Real.log
      (1 + (8 * (1 + Real.sqrt M) / (p / 32)) * (3 * Real.sqrt M))) < p / 2 ∧
    (∀ _i : W.weights, a * Real.sqrt (S.s.val / 2) ≤ aRow) ∧
    (∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
      VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M) ∧
    ∀ {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum D S.P β),
      rgTorusShapeNorm d.T ≤ S.H.val → lo ≤ (d.T.scale : ℝ) * (S.s.val / 2) →
      d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
      UVSectionS8ShortCovarianceCapsAt d aRow M (p / 32)
  analytic : ∃ bRate cInt cGram δInv Ci' Cg' Cp' : ℝ, 6 * a ≤ bRate ∧ 0 ≤ Ci' ∧
    VacuumPlanarMemberScaleCaps S.ε S.s.val S.b S.ρ δInv cInt cGram Ci' Cg' Cp' ∧
    ∀ᶠ β : ℝ in atTop, ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
      ‖z.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
      let U := sourceFastSetup (S.P.fast i) z
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (S.P.O i z) (movingNativeCorrectionSymbol (S.P.O i z)))
        bRate U.s0.val cInt cGram) ∧
      ‖U.y‖ ≤ U.s0.val ∧ 6 * Fintype.card JetLeg * cInt * ‖U.y‖ ≤ 1 / 2

/-- Every receiving tuple on the selected member has a fibre price and the
same scale-sensitive rooted bound above the common torus floor. -/
theorem s8Selection_shortFibrePrice_and_rootedSum
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {a p : ℝ} (hShort : S8SelectedShortCaps S a p) :
    ∃ budget : ℝ, ∃ N : ℕ, 0 < budget ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        let d := (s8DatumOfTuple S x).toPhysicalDatum
        ∃ price : ∀ k, UVSmallTupleCarrier (F.D.slice β) d.T k → ℝ≥0∞,
          UVSectionS8ShortFibrePrice d S.κ S.ρ price ∧
          (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale S.Cd S.cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt (d.T.scale * (S.s.val / 2))) / 2) := by
  by_cases hW : Nonempty W.weights
  · obtain ⟨i⟩ := hW
    obtain ⟨M, δ, aRow, lo, hM, ⟨packing⟩, hMargin, hRow, hInv, hCov⟩ := hShort.covariance
    obtain ⟨bRate, cInt, cGram, δInv, Ci', Cg', Cp', hRate, hCi', hCaps, hAnalytic⟩ :=
      hShort.analytic
    have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
    have hθ := hShort.theta.trans (div_le_div_of_nonneg_left
      (by positivity [hShort.pressure_pos] : 0 ≤ p / 32)
      (by positivity : 0 < 4 * Real.exp 4)
      (by nlinarith [Real.exp_pos (4 : ℝ)] : 4 * Real.exp 4 ≤ 2 * (4 * Real.exp 4)))
    obtain ⟨budget, N, hBudget, hEvent⟩ := uvSectionS8ShortFibrePrice_eventually_of_selectedCaps
      F.D S.P S.support.property S.floorRate S.κ.property.le hρ S.H.property
      (by positivity [hShort.pressure_pos] : 0 < p / 32) hM.le hShort.pressure_pos
      S.Cd.property S.cd.property hShort.thermal.1 hShort.thermal.2 hShort.pressure packing
      hMargin hShort.rate_pos hShort.chartRate (hRow i) hRate (hShort.external i) hShort.scale hθ
      hCi' hCaps hInv hAnalytic hCov
    refine ⟨budget, N, hBudget, ?_⟩
    filter_upwards [hEvent] with β hβ
    intro Nseed x hSize d
    have hShape := (F.D.shapeConstant_bound β x.p.hβ).trans S.shape
    exact hβ d hSize (x.signed x.h₀).1 x.p.tuned hShape
      x.p.unit.1 x.p.unit.2.1 x.p.unit.2.2
  · exact ⟨1, 0, one_pos, Eventually.of_forall fun _ _ x => (hW ⟨x.p.i⟩).elim⟩

/-- The scale and weight reserves used by the original stopped cutoff-zero prefix API. -/
structure S8SelectedStoppedPreflightLegacy {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (lo : ℝ) (hlo : 0 < lo) : Prop where
  uvReceive : S.s.val ≤ Classical.choose
    (physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows 𝓕 F.D hL hP W
      S.support.property S.H.property hlo)
  uvVacuum : S.s.val ≤ Classical.choose
    (let p := freeDimerPressure_uniform_lowerBound W
     physicalTorusNativeRepeatedVacuum_of_commonChart F.D hL hP W S.support.val
       (Classical.choose p) S.support.property (Classical.choose_spec p).1 (Classical.choose_spec p).2)
  reference : S.s.val ≤ Classical.choose
    (criticalReference_admissible_on_packetOneMember S.support.val S.support.property)
  compensated : ∃ η Ci Cg : ℝ, 0 < η ∧ 0 < Ci ∧ 0 < Cg ∧
    4 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val ∧ S.ρ ≤ S.ε.val⁻¹ ∧
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt Cg / S.ρ) ≤ 1 ∧
    ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
      let O := S.P.O i y
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
        (2 * S.κ.val) (infraredScale O.shell 0) Ci Cg)
  sampled : ∃ (C : JetFlowConstants) (cap e κ : ℝ),
    0 < cap ∧ S.s.val ≤ cap ∧ 0 < e ∧
    C.κ ≤ S.κ.val ∧ 2 * C.ρ ≤ S.ρ ∧ Real.sqrt 2 * C.κ ≤ κ ∧
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
    ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
      let D := physicalNativeShellChart (movingNativeChart (S.P.O i y))
      let D' := criticalHalfCutoff D
      ∀ (z : ℕ → ℝ), z 0 = 0 → (∀ k, |z k| ≤ e) →
      ∀ j, SourceRGShellBounds D j κ C.c₁ C.cΓ
        (criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
          z (criticalCumulativeNormalization z) false j)

/-- The sampled shell bound and the physical Gram and degree reserves at the
same stopping length, shell inverse bound and calculus constants. -/
@[expose] def S8SelectedStoppedSampledReserve {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (lo I : ℝ) : Prop :=
  ∃ (C : JetFlowConstants) (cap e κ cPlanar : ℝ),
    0 < cap ∧ S.s.val ≤ cap ∧ 0 < e ∧
    C.κ ≤ S.κ.val ∧ 2 * C.ρ ≤ S.ρ ∧ Real.sqrt 2 * C.κ ≤ κ ∧
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
    0 < cPlanar ∧ lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ ∧
    50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ ∧
    ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
      let D := physicalNativeShellChart (movingNativeChart (S.P.O i y))
      let D' := criticalHalfCutoff D
      ∀ (z : ℕ → ℝ), z 0 = 0 → (∀ k, |z k| ≤ e) →
      ∀ j, SourceRGShellBounds D j κ C.c₁ cPlanar
        (criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
          z (criticalCumulativeNormalization z) false j)

/-- The stopped preflight together with the long-native stencil and activity reserves.
The constructor upgrades the original preflight when both long-native bounds are supplied. -/
structure S8SelectedStoppedPreflight {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (pressure : Pos) (lo : ℝ) (hlo : 0 < lo) : Prop
    extends S8SelectedStoppedPreflightLegacy S hL hP lo hlo where
  longNativeStencil : S.s.val ≤ Classical.choose
    (physicalVacuumTorusStencil_selectCap_of_supportBound (lo := lo) (η := pressure.val / 16)
      S.support.property S.H.property hlo (by positivity [pressure.property]))
  longNativeReserve : ∃ E > 0, S.P.C.externalMass ≤ E ∧
    pressure.val / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * E)) * (4 * Real.exp 4)) +
      2 * (pressure.val / 32) ≤ pressure.val / 4

/-- Upgrade the stopped-prefix preflight with the stencil cap and activity reserve
for the same member. -/
theorem S8SelectedStoppedPreflight.of_legacy
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {pressure : Pos} {lo : ℝ} {hlo : 0 < lo}
    (hLegacy : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (hStencil : S.s.val ≤ Classical.choose
      (physicalVacuumTorusStencil_selectCap_of_supportBound (lo := lo) (η := pressure.val / 16)
        S.support.property S.H.property hlo (by positivity [pressure.property])))
    (hReserve : ∃ E > 0, S.P.C.externalMass ≤ E ∧
      pressure.val / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * E)) * (4 * Real.exp 4)) +
        2 * (pressure.val / 32) ≤ pressure.val / 4) :
    S8SelectedStoppedPreflight S hL hP pressure lo hlo :=
  ⟨hLegacy, hStencil, hReserve⟩

private theorem s8ShortGramWeight
    (cΓ cGram Ltrim cg cΓUV CgCorr shortGram nativeGram degree : ℝ) (hLtrim : 0 ≤ Ltrim) :
    ∃ ρ : ℝ, 2 ≤ ρ ∧ 16 * Real.sqrt cΓ ≤ ρ ∧ 50 * Real.sqrt cGram ≤ ρ ∧
      16 * (1 + Ltrim) * Real.sqrt cg ≤ ρ ∧ 16 * Real.sqrt cΓUV ≤ ρ ∧
      16 * Real.sqrt CgCorr ≤ ρ ∧ 16 * Real.sqrt shortGram ≤ ρ ∧
      8 * Real.sqrt nativeGram ≤ ρ ∧ degree ≤ ρ := by
  let ρ := 2 + 16 * Real.sqrt cΓ + 50 * Real.sqrt cGram +
    16 * (1 + Ltrim) * Real.sqrt cg + 16 * Real.sqrt cΓUV + 16 * Real.sqrt CgCorr +
    16 * Real.sqrt shortGram + 8 * Real.sqrt nativeGram + max 0 degree
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [ρ] <;>
    linarith only [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram,
      mul_nonneg (by positivity : 0 ≤ 16 * (1 + Ltrim)) (Real.sqrt_nonneg cg),
      Real.sqrt_nonneg cΓUV, Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg shortGram,
      Real.sqrt_nonneg nativeGram, le_max_left 0 degree, le_max_right 0 degree]

/-- Extra scale and degree bounds to impose before the pressure member, and
a certificate built on that member before any receiving windows are selected. -/
structure S8SelectionTrialExtension (F : Family) (W : CoefficientRgCompactLiquidWeightSet) where
  scale : Pos → Pos → Pos
  parameter : Pos
  degree : Pos → Pos → Pos
  Result : S8Selection F W → Prop
  certify : ∀ S : S8Selection F W,
    S.s.val ≤ (scale S.support S.floorRate).val → S.b ≤ parameter.val →
    (degree S.support S.floorRate).val ≤ S.ε.val⁻¹ →
    S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val →
    (∃ A : ℝ, ∀ i y k, k ∈ momentumSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup (S.P.fast i) y) k‖ ≤ A) →
    (∃ envelope : HexCoord → ℝ, ∀ i, (S.P.K i).envelope = envelope) →
    (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
      Summable (fun x => firstIntegrationSpatialWeight S.P.C.externalExponent x * row x) ∧
      ∀ i y x, ‖(S.P.K i).externalKernel y x‖ ≤ row x) →
    S8TunedMarkedBudget S →
    ∃ Y : ℝ, S.Y ≤ Y ∧
      ∀ hY : 0 ≤ Y, Result { S with Y := Y, yNonneg := hY }

/-- The existing selection request with no extra certificate. -/
@[expose] def S8SelectionTrialExtension.trivial (F : Family) (W : CoefficientRgCompactLiquidWeightSet) :
    S8SelectionTrialExtension F W where
  scale := fun _ _ => ⟨1, one_pos⟩
  parameter := ⟨1, one_pos⟩
  degree := fun _ _ => ⟨1, one_pos⟩
  Result := fun _ => True
  certify S _ _ _ _ _ _ _ _ := ⟨S.Y, le_rfl, fun _ => True.intro⟩

/-- A positive marked radius and finite budget uniform over the selected member's receivers. -/
@[expose] def S8SelectedPositiveMarkedRadius {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) : Prop :=
  ∃ (rad : NNReal) (budget : ℝ≥0∞), 0 < rad ∧ budget < ⊤ ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree rad ≤ budget

/-- Choose the joint member with the pressure packing used in all marked
and receiving windows. -/
theorem s8Selection_exists_equalChartHalves_withTrialExtension
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (stoppedScale : Pos → Pos → Pos)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (space selectedCap : Pos) (κres aLong pr extBound c₁ : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound),
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S.s.val ≤ (stoppedScale S.support ⟨pr, hPr⟩).val ∧
      S8SelectedLongNativeCaps S pr ∧ S8SelectedShortCaps S aLong pr ∧
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      3 * aLong ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.κ = space ∧ (∀ Nseed, S8PhysicalEntry S Nseed) ∧
      (∀ Nseed : ℕ, exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget) ∧
      aLong = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧
      0 < κres ∧ aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres ∧
      0 < c₁ ∧
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
      S.P.C.externalMass ≤ extBound ∧ S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val ∧
      (∀ i : W.weights, pr ≤ freeDimerPressure i.val ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent ∧
        3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      pr / 16 + 2 * ((2 * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 ∧
      (∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b) T twist,
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
          4 * extBound) ∧
      (∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
        ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
            (min κline S.floorRate.val) S.s.val Ci Cg) ∧
          Summable (fun x : ℤ × ℤ =>
            firstIntegrationSpatialWeight
              (((min κline S.floorRate.val) / Real.sqrt (Real.sqrt 2)) *
                Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
          ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
          4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2) ∧
      ∃ (Bmark qmark : ℝ), 0 < Bmark ∧ Bmark ≤ S.Cd.val ∧
        S.cd.val ≤ qmark ∧ qmark ≤ S.cm.val ∧
        (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
          (i : W.weights) (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          ∃ y : DressedSourceParameter S.s.val S.b,
            ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedStoppedPreflight S hexistence hparity ⟨pr, hPr⟩ lo hlo ∧
          S8SelectedNativeComparison S lo I c₁ cΓ ∧
          S8SelectedStoppedSampledReserve S lo I) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  rcases H with ⟨H, hH⟩
  obtain ⟨support, exteriorRate, extBound, hSupport, hExterior, hExtBound, hSelect⟩ :=
    generalFamilyVacuumPacketOneMemberWithExponentsAndJointRows_of_packingChoice
      F hF W hexistence hparity hbulk
  let pressureSpec := freeDimerPressure_uniform_lowerBound W
  let pr := Classical.choose pressureSpec
  have ⟨hpr, hprW⟩ := Classical.choose_spec pressureSpec
  let vacuumSpec := physicalTorusNativeRepeatedVacuum_of_commonChart F.D hexistence hparity W
    support pr hSupport hpr hprW
  let referenceSpec := criticalReference_admissible_on_packetOneMember support hSupport
  obtain ⟨_, _, hCapReference, _, _, _⟩ := Classical.choose_spec referenceSpec
  obtain ⟨capSampled, eSampled, κSampled, cSampled, gSampled, hCapSampled, heSampled,
    hκSampled, hcSampled, hgSampled, hSampled⟩ :=
    physicalPacketFour_matchedShells_of_supportBound support hSupport
  obtain ⟨κCalc, hκCalc, hCalc⟩ :=
    @jetFlow_choose_calculus_constants lastMode_commonF54SamplingKernel
  have hpressure (i : W.weights) : pr ≤ freeDimerPressure i.val := hprW i.val i.property
  obtain ⟨lo, hlo, κVac, I, c₁, cΓ, hκVac, hI, hc₁, hcΓ, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
      F.D hexistence hparity W support H hSupport hH hShape
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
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
  obtain ⟨κwork, hκwork, hWorkBase, hLongExt, hLongShell, haLongNative, hFastNative⟩ :=
    s8SpatialWeightForLongPrincipal hκworkBase hDlong hExterior
      hκprincipal hκShell hκNative
  have hNativeRes : κNative ≤ κres := (min_le_left ..).trans (min_le_left ..)
  have haLongRes := haLongNative.trans hNativeRes
  have hFastRes := hFastNative.trans hNativeRes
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
  obtain ⟨Ccmp, hCcmpκ, hCcmp₁, hCcmpΓ, hCcmp⟩ := hCalc κcmp
    ((min_le_right ..).trans (min_le_left ..)) cSampled (4 * gPhysical) hcSampled (by positivity)
  have hCost : gPhysical ≤ Ccmp.cΓ := by rw [hCcmpΓ]; linarith
  have hDegree : 50 * Real.sqrt gPhysical ≤ Ccmp.ρ := by
    have h := Ccmp.gram_reserve
    rw [hCcmpΓ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
      ← mul_div_assoc, div_le_iff₀ (by linarith [Ccmp.rho_ge_one])] at h
    linarith [Real.sqrt_nonneg gPhysical]
  obtain ⟨ρ, hρ, hVacGram, hGridGram, hTrimGram, hUVGramBound, hCorrGram, hGram, hGram', hCcmpρ⟩ :=
    s8ShortGramWeight cΓ cGram Ltrim cg cΓUV CgCorr shortGram CgramRes' (2 * Ccmp.ρ) hLtrim
  let ρwork := (5/4)*ρ
  let rateArg : {x : ℝ // 0 < x} := ⟨exteriorRate, hExterior⟩
  have hN4 : ∀ (sp rt : {x : ℝ // 0 < x}), ∃ S bCap degree₄ C₀ : ℝ,
      0 < S ∧ 0 < bCap ∧ 0 < degree₄ ∧ 0 < C₀ ∧ _ := fun sp rt =>
    physicalPacketFour_nativeMatchedEndpoint_on_markedMember F W hexistence hparity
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
  let extraScale := min (extension.scale sp rateArg).val stopCap.val
  obtain ⟨s, b, P, hGoodAt, hsBoth, hbBoth, hMass, hExp, hsZero, hbZero, hFast, hEnvelope, hRow,
      pressure, a, σ, Bmark, qmark, ha, hσ, _, hBmark, hqmark, hMarked⟩ :=
    hSelect ε (min capSelected extraScale) (min scaleSelected extension.parameter.val)
      (lt_min hCapSelected (lt_min (extension.scale sp rateArg).property stopCap.property))
      (lt_min hScaleSelected extension.parameter.property) Good
      (fun C s hs => hGood C s (hs.trans (min_le_left ..)))
  have hs : s.val ≤ capSelected := hsBoth.trans (min_le_left ..)
  have hsExtra : s.val ≤ (extension.scale sp rateArg).val :=
    (hsBoth.trans (min_le_right ..)).trans (min_le_left ..)
  have hsStopCap : s.val ≤ stopCap.val :=
    (hsBoth.trans (min_le_right ..)).trans (min_le_right ..)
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
    have hOrder : Weak51.s8TunedPressureOrder = s8ShortPackingOccurrenceOrder := rfl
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
  obtain ⟨hbOne, hbReceiver, hReserve, hA, hAnalyticReserves⟩ := hReserveCaps P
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
  have hExtended : extension.Result S := hExtension hYpos
  have hPositiveMarked : S8SelectedPositiveMarkedRadius S := by
    refine ⟨σ, ENNReal.ofReal (Bmark * (1 + (σ : ℝ))), hσ, ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hMarked, eventually_ge_atTop (0 : ℝ)] with β hMark hβ
    intro Nseed x
    obtain ⟨_, hMark⟩ := hMark
    have hAt := (hMark x.ξ x.i x.y x.sites).1 σ le_rfl
    rw [show Weak51.s8TunedPressureOrder = s8ShortPackingOccurrenceOrder from rfl] at hAt
    exact hAt.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hqmark.le) (Real.rpow_nonneg hβ _))) le_rfl)
      hBmark.le))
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
  refine ⟨S, ⟨space, hSpace⟩, ⟨capSelected, hCapSelected⟩, κres, aLong, pr, extBound, cRecv,
    hpr, hExtBound, hExtended, hPositiveMarked, hsStopCap, hNativeCaps, hShort, hs, fun _ => (((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..),
    hLongPos, hPrincipalRate, hLongExt, hChartRate, hRateEq,
    hcdCutLe.trans (min_le_left ..), hcdCutLe.trans (min_le_right ..), rfl, rfl,
    physicalT3_uvSectionS8Mass_of_selectorRows S, s8PlaneExitInput S, haLongEq,
    hκres, haLongRes, hFastRes, hcRecv, hbReceiver, hMass, ha, ?_, hReserve, hA,
    ⟨Mline, κline, CiLine, CgLine, hMline, hκline, hCiLine, hCgLine, hLineAt⟩, Bmark, cd.val, hBmark, ?_, le_rfl, hcdChart, ?_, ?_, ?_⟩
  · intro i
    have hLongRow : aLong ≤ exteriorRate := by
      have hpos : 0 ≤ aLong := by dsimp only [aLong]; positivity
      change 3 * aLong ≤ exteriorRate at hLongExt
      linarith only [hLongExt, hpos]
    have hhalf : Real.sqrt (s.val / 2) ≤ Real.sqrt s.val :=
      Real.sqrt_le_sqrt (half_le_self s.property.le)
    exact ⟨hpressure i, (hExp i).1, (hExp i).2,
      (mul_le_mul_of_nonneg_right hLongExt (Real.sqrt_nonneg _)).trans (hExp i).1,
      (mul_le_mul hLongRow hhalf (Real.sqrt_nonneg _) hExterior.le).trans (hExp i).2⟩
  · exact le_mul_of_one_le_left hBmark.le hK₄
  · filter_upwards [hMatch Cd.val cd.val le_rfl cd.property hcdMark] with β hβ
    intro hRange ξ i sites
    obtain ⟨y, hy, hw, _⟩ := hβ hRange ξ i sites
    exact ⟨y, hPointNorm hy, hw⟩
  · refine ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, ?_, ?_, ?_⟩,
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
      refine ⟨Ccmp, capSampled, eSampled, κSampled, gSampled, hCapSampled, hsSampled, heSampled,
        hCcmpκ.le.trans (min_le_left ..), hCcmpρ, ?_, hCcmp, hgSampled, ?_, ?_, ?_⟩
      · have hκ' : Ccmp.κ ≤ κSampled / 2 :=
          hCcmpκ.le.trans ((min_le_right ..).trans (min_le_right ..))
        exact (mul_le_mul_of_nonneg_right hRoot Ccmp.κ_pos.le).trans (by linarith)
      · simpa only [S, hCcmp₁] using hCost
      · simpa only [S, hCcmp₁] using hDegree
      · simpa only [S, hCcmp₁] using hSampled W s b P hsSampled
    · filter_upwards [hMatch Cd.val cd.val le_rfl cd.property hcdMark] with β hβ
      intro hRange ξ i sites
      obtain ⟨y, hy, hw, hMatched⟩ := hβ hRange ξ i sites
      exact ⟨y, hw, hPointNorm hy, hMatched⟩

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

    · let pOuter := max pr pressure.floor
      let q := exteriorRate * Real.sqrt s.val
      have hq : 0 < q := mul_pos hExterior (Real.sqrt_pos.2 s.property)
      have hOutputCap : s.val ≤ capOutput :=
        ((((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans
          (min_le_right ..)).trans (min_le_right ..))
      have hqSmall : q ≤ min 1 (pr / 96) := by
        have hr : 0 ≤ min 1 (pr / 96) / exteriorRate := by positivity
        have ht := (Real.sqrt_le_sqrt hOutputCap).trans_eq (Real.sqrt_sq hr)
        rw [le_div_iff₀ hExterior, mul_comm] at ht
        exact ht
      let aOutput : Pos := ⟨min a.val (q/4), lt_min a.property (by positivity)⟩
      refine ⟨aOutput, min_le_left .., ?_, ?_⟩
      · change 2 * κ * Real.sqrt s.val < min a.val (q/4)
        have hwork : κwork * Real.sqrt s.val ≤ q / 16 := by
          calc
            _ ≤ (exteriorRate / 16) * Real.sqrt s.val :=
              mul_le_mul_of_nonneg_right hWorkExterior (Real.sqrt_nonneg _)
            _ = q / 16 := by dsimp only [q]; ring
        rw [show 2 * κ = κwork by dsimp only [κ]; ring]
        exact lt_min (hwork.trans_lt (by linarith only [ha, hq]))
          (hwork.trans_lt (by linarith only [hq]))
      · intro d hd
        by_cases hNonempty : Nonempty W.weights
        · let E := firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * S.markDegree.val)
          have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => P.C)
              (fun i => freeDimerPressure (P.K i).weights) S.markDegree.val pOuter
              P.C.scale P.C.ordinaryMass E q P.C.externalMass P.C.rowMass :=
            ⟨⟨by positivity, lt_of_lt_of_le hpr (le_max_left ..), P.C.scale_pos,
              (pressure.margin hNonempty).trans (div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)),
              fun i => max_le (by simpa only [P.weight_eq i] using hpressure i) (pressure.pressure i),
              fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, S.markDegree.property.le, hq,
              fun i => (hExp i).2, fun i => (hExp i).1, fun _ => le_rfl, fun _ => le_rfl⟩
          have hqOne := hqSmall.trans (min_le_left ..)
          have hqPr := hqSmall.trans (min_le_right ..)
          have hqOuter : q / 2 ≤ pOuter / 48 := by
            have hpOuter : pr ≤ pOuter := le_max_left ..
            linarith only [hqPr, hpOuter, hpr]
          have haOutput : aOutput.val ≤ min (min q 1 / 2) (pOuter / 48) / 2 := by
            rw [min_eq_left hqOne, min_eq_left hqOuter]
            exact (min_le_right _ _).trans_eq (by ring)
          filter_upwards [s8Receiver_outputBounds_of_explicitSpatialRate F.D hexistence hparity P.K
            S.markDegree hInputs aOutput haOutput d hd] with β hOut
          intro hβ ξ i y sites Q
          exact hOut hβ ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β) Q i y
            P.packingSize (P.packing i) sites
        · exact Eventually.of_forall fun _ _ _ i => (hNonempty ⟨i⟩).elim

/-- Supply the principal component on the same member and short pressure packing. -/
theorem s8Selection_exists_withLongPrincipal_andTrialExtension
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (stoppedScale : Pos → Pos → Pos)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (space : Pos) (cap κShell Ci Cg a p E η : ℝ)
      (N : ℕ) (budget : ℝ≥0) (rate : Pos),
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedLongNativeCaps S p ∧ S8SelectedShortCaps S a p ∧
      S.H = H ∧ S.κ = space ∧ 0 < cap ∧ 0 < κShell ∧ 0 < Ci ∧ 0 < Cg ∧
      0 < p ∧ 0 < E ∧ 0 < η ∧ η ≤ p / 16 ∧
      S.s.val ≤ cap ∧ S.P.C.externalMass ≤ E ∧
      0 < a ∧ a = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧ 3 * a ≤ κShell ∧ 3 * a ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ a / 2 ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p ≤ freeDimerPressure i.val ∧
        3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        a * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β),
        let setup := sourceFastSetup (S.P.fast x.p.i) x.p.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (S.P.O x.p.i x.p.y) (vacuumPlanarSectionDiagonal (S.P.O x.p.i x.p.y) 0))
          κShell setup.s0.val Ci Cg) ∧
        setup.s0.val = S.s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖setup.y‖ ≤ 1 / 2) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (i : W.weights) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∃ y : DressedSourceParameter S.s.val S.b,
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      0 < budget ∧ rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 2)) ∧
      (∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate) ∧
      ∃ hp : 0 < p, S.s.val ≤ (stoppedScale S.support ⟨p, hp⟩).val ∧
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
            S8SelectedStoppedPreflight S hexistence hparity ⟨p, hp⟩ lo hlo ∧
            S8SelectedNativeComparison S lo I c₁ cΓ ∧
          S8SelectedStoppedSampledReserve S lo I) ∧
          (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨p, hp⟩ := by
  have hWitnesses (sp : Pos) := s8PrincipalShell_beforeFloor F (W := W) sp.property
  choose κShell Ci Cg hκShell hCi hCg hShell using hWitnesses
  have hCaps (sp E p ρ : Pos) :=
    uvLongPrincipal_memberScalarMargins_of_exteriorCap sp.property E.property (hCg sp)
      ρ.property (show 0 < p.val / 16 by positivity [p.property]) p.property
  choose cap hCap hMargins using hCaps
  let shellRate (sp : Pos) : Pos := ⟨κShell sp, hκShell sp⟩
  obtain ⟨sel, space, selectedCap, _, a, p, E, _, hp, hE, hExtended, hPositiveMarked, hsStopCap, hNativeCaps, hShort, hs, hsCap, ha, haShell, haExterior,
    hChartRate, hRateEq, hcdt, hcdf, hSelH, hspace, _, _, haNative, _, _, _, _, _, hMass, _, hExp, _, _, _,
    _, _, _, _, _, _, hMarked, hComparison, hReceiverGuards⟩ :=
    s8Selection_exists_equalChartHalves_withTrialExtension
      F hF W hexistence hparity hbulk hBrouwer hPrinted extension stoppedScale H hShape shellRate (fun sp E p ρ => ⟨cap sp E p ρ, hCap sp E p ρ⟩)
  have hρ : 0 < sel.ρ := lt_of_lt_of_le (by norm_num) sel.rho
  let pArg : Pos := ⟨p, hp⟩
  let eArg : Pos := ⟨E, hE⟩
  let ρArg : Pos := ⟨sel.ρ, hρ⟩
  let η := p / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hscale : sel.s.val ≤ cap sel.support eArg pArg ρArg := hs.trans (hsCap hρ)
  obtain ⟨hLoss, hGram, hArity⟩ := hMargins sel.support eArg pArg ρArg sel.P hMass hscale
  let rate : Pos := ⟨a / (2 * Real.sqrt (24 * H.val)), by positivity [H.property]⟩
  have hShellAt := hShell sel.support (H := sel.H.val) (Cd := sel.Cd.val) (Y := sel.Y)
    (planeExponent := sel.κ.val) (planeSpace := sel.κ.val) (planeDecay := sel.decay.val)
    (planeρ := sel.ρ) (planeRadius := sel.radius.val) (planeAmplitude := sel.amp.val)
    (planeBudgetCap := sel.cm.val) sel.floorRate.property sel.cd.property sel.P
  have hPressure (i : W.weights) := (hExp i).1
  have hExternal (i : W.weights) := (hExp i).2.2.2.1
  have hRow (i : W.weights) := (hExp i).2.2.2.2
  have hBudget : ∃ (N : ℕ) (budget : ℝ), 0 < budget ∧
      LongPrincipalInput sel.P T₈[sel,N] Rows₈[sel,N] sel.κ sel.ρ sel.Cd sel.cd rate budget := by
    by_cases hW : Nonempty W.weights
    · obtain ⟨i⟩ := hW
      obtain ⟨N, budget, hbudget, hPrincipal⟩ :=
        s8LongPrincipal_of_certifiedScalarMargins F sel.P (η := η) (a := a)
          (κ := sel.κ.val) (ρ := sel.ρ) (rate := rate.val) hexistence hparity
          sel.support.property (hCi sel.support) (hCg sel.support)
          sel.H.property (by simpa only [hSelH] using hShape)
          sel.Cd.property sel.cd.property hcdt hcdf
          hp hPressure hη le_rfl ha sel.κ.property.le hρ
          (by simpa only [hSelH] using hChartRate)
          (by simpa only [hSelH] using le_of_eq hRateEq)
          hShellAt (hExternal i) (hRow i) haShell hLoss hGram hArity
      exact ⟨N, budget, hbudget, s8Input_of_jointMember sel N (hPrincipal N le_rfl)⟩
    · exact ⟨0, 1, one_pos, Filter.Eventually.of_forall fun β x => (hW ⟨x.p.i⟩).elim⟩
  obtain ⟨N, budget, hbudget, hAtFloor⟩ := hBudget
  have hAtSize : ∀ᶠ β : ℝ in atTop,
      ∀ (Nseed : ℕ) (x : S8ReceiverTuple sel Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] sel.κ sel.ρ (sel.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale sel.Cd sel.cd β)
          (uvSectionS8Component (x.rows sel) 2) := by
    filter_upwards [hAtFloor] with β hβ
    intro Nseed x hSize
    exact hβ (x.withTorusFloor sel hSize)
  refine ⟨sel, space, cap sel.support eArg pArg ρArg,
    κShell sel.support, Ci sel.support, Cg sel.support, a, p, E, η, N, ⟨budget, hbudget.le⟩,
    rate, hExtended, hPositiveMarked, hNativeCaps, hShort, hSelH, hspace, hCap sel.support eArg pArg ρArg,
    hκShell _, hCi _, hCg _, hp, hE, hη, le_rfl, hscale, hMass, ha,
    (by simpa only [hSelH] using haNative), haShell, haExterior, hChartRate, hcdt, hcdf,
    fun i => ⟨hPressure i, hExternal i, hRow i⟩, ?_, hMarked, ?_, hbudget, le_rfl, hAtSize, ?_, hp, hsStopCap, hComparison, hReceiverGuards⟩
  · filter_upwards [hShellAt] with β hβ
    intro Nseed x
    exact hβ Nseed (s8DatumOfTuple sel x)
  · intro ξ
    exact (eventually_exists_torus_ge_scale hF.1 ⟨ξ.val, ξ.property⟩ hF.2.2.2).mono
      (fun _ h => h N)
  · intro Nseed hN
    have hCapN : LongPrincipalInput sel.P T₈[sel,Nseed] Rows₈[sel,Nseed]
        sel.κ sel.ρ sel.Cd sel.cd rate budget := by
      exact hAtSize.mono fun _ h x => h Nseed x (hN.trans x.p.size)
    exact ⟨hCapN, s8PhysicalEntry_with_principal sel Nseed _ rate hCapN⟩

/-- Choose the joint member with the pressure packing and the fixed-weight native comparison. -/
theorem s8Selection_exists_equalChartHalves_withNativeComparison_of_shortPackingAndStoppedPreflight
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (space selectedCap : Pos) (κres aLong pr extBound c₁ : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound),
      S8SelectedShortCaps S aLong pr ∧
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      3 * aLong ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.κ = space ∧ (∀ Nseed, S8PhysicalEntry S Nseed) ∧
      (∀ Nseed : ℕ, exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget) ∧
      aLong = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧
      0 < κres ∧ aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres ∧
      0 < c₁ ∧
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
      S.P.C.externalMass ≤ extBound ∧ S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val ∧
      (∀ i : W.weights, pr ≤ freeDimerPressure i.val ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent ∧
        3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      pr / 16 + 2 * ((2 * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 ∧
      (∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b) T twist,
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
          4 * extBound) ∧
      (∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
        ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
            (min κline S.floorRate.val) S.s.val Ci Cg) ∧
          Summable (fun x : ℤ × ℤ =>
            firstIntegrationSpatialWeight
              (((min κline S.floorRate.val) / Real.sqrt (Real.sqrt 2)) *
                Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
          ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
          4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2) ∧
      ∃ (Bmark qmark : ℝ), 0 < Bmark ∧ Bmark ≤ S.Cd.val ∧
        S.cd.val ≤ qmark ∧ qmark ≤ S.cm.val ∧
        (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
          (i : W.weights) (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          ∃ y : DressedSourceParameter S.s.val S.b,
            ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedStoppedPreflight S hexistence hparity ⟨pr, hPr⟩ lo hlo ∧
          S8SelectedNativeComparison S lo I c₁ cΓ) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  obtain ⟨S, space, cap, κres, a, p, E, c₁, hp, hE, _, _, _, _, h⟩ :=
    s8Selection_exists_equalChartHalves_withTrialExtension F hF W hexistence hparity hbulk hBrouwer
      hPrinted (S8SelectionTrialExtension.trivial F W) (fun _ _ => ⟨1, one_pos⟩)
      H hShape principalShellRate principalScaleCap
  refine ⟨S, space, cap, κres, a, p, E, c₁, hp, hE, ?_⟩
  rcases h with ⟨hShort, hs, hsCap, ha, haS, haR, hκ, hRate, hcd, hcdp, hH, hspace, hEntry,
    hExit, haEq, hRes, haRes, hFast, hc₁, hb, hMass, hFloor, hExp, hMargin, hReceive, hLine,
    Bmark, qmark, hB, hBcd, hq, hqcm, hMarked, ⟨hComparison, hMatch⟩, hGuards⟩
  obtain ⟨lo, I, ci, cg, hlo, hI, hci, hcg, hPreflight, hNative, _⟩ := hComparison
  exact ⟨hShort, hs, hsCap, ha, haS, haR, hκ, hRate, hcd, hcdp, hH, hspace, hEntry,
    hExit, haEq, hRes, haRes, hFast, hc₁, hb, hMass, hFloor, hExp, hMargin, hReceive, hLine,
    Bmark, qmark, hB, hBcd, hq, hqcm, hMarked, ⟨⟨lo, I, ci, cg, hlo, hI, hci, hcg,
      hPreflight, hNative⟩, hMatch⟩, hGuards⟩

/-- Supply the principal component with the fixed-weight native comparison. -/
theorem s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison_of_shortPackingAndStoppedPreflight
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (space : Pos) (cap κShell Ci Cg a p E η : ℝ)
      (N : ℕ) (budget : ℝ≥0) (rate : Pos),
      S8SelectedShortCaps S a p ∧
      S.H = H ∧ S.κ = space ∧ 0 < cap ∧ 0 < κShell ∧ 0 < Ci ∧ 0 < Cg ∧
      0 < p ∧ 0 < E ∧ 0 < η ∧ η ≤ p / 16 ∧
      S.s.val ≤ cap ∧ S.P.C.externalMass ≤ E ∧
      0 < a ∧ a = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧ 3 * a ≤ κShell ∧ 3 * a ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ a / 2 ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p ≤ freeDimerPressure i.val ∧
        3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        a * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β),
        let setup := sourceFastSetup (S.P.fast x.p.i) x.p.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (S.P.O x.p.i x.p.y) (vacuumPlanarSectionDiagonal (S.P.O x.p.i x.p.y) 0))
          κShell setup.s0.val Ci Cg) ∧
        setup.s0.val = S.s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖setup.y‖ ≤ 1 / 2) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (i : W.weights) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∃ y : DressedSourceParameter S.s.val S.b,
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      0 < budget ∧ rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 2)) ∧
      (∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate) ∧
      ∃ hp : 0 < p,
        ((∃ lo I c₁ cΓ : ℝ, ∃ hlo : 0 < lo, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
            S8SelectedStoppedPreflight S hexistence hparity ⟨p, hp⟩ lo hlo ∧
            S8SelectedNativeComparison S lo I c₁ cΓ) ∧
          (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨p, hp⟩ := by
  obtain ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, _, _, _, h⟩ :=
    s8Selection_exists_withLongPrincipal_andTrialExtension F hF W hexistence hparity hbulk hBrouwer
      hPrinted (S8SelectionTrialExtension.trivial F W) (fun _ _ => ⟨1, one_pos⟩) H hShape
  refine ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, ?_⟩
  rcases h with ⟨hShort, hH, hκ, hCap, hShell, hCi, hCg, hp, hE, hη, hηp, hs, hMass,
    ha, haEq, haS, haR, hRate, hcd, hcdp, hExp, hShellAt, hMarked, hTori, hBudget,
    hRateLe, hAtSize, hEntry, hp', _, ⟨hComparison, hMatch⟩, hGuards⟩
  obtain ⟨lo, I, ci, cg, hlo, hI, hci, hcg, hPreflight, hNative, _⟩ := hComparison
  exact ⟨hShort, hH, hκ, hCap, hShell, hCi, hCg, hp, hE, hη, hηp, hs, hMass,
    ha, haEq, haS, haR, hRate, hcd, hcdp, hExp, hShellAt, hMarked, hTori, hBudget,
    hRateLe, hAtSize, hEntry, hp', ⟨⟨lo, I, ci, cg, hlo, hI, hci, hcg,
      hPreflight, hNative⟩, hMatch⟩, hGuards⟩

/-- Select a common native member and chart with the late short packing. -/
theorem s8Selection_exists_equalChartHalves_withNativeComparison_of_shortPacking
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (space selectedCap : Pos) (κres aLong pr extBound c₁ : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound),
      S8SelectedShortCaps S aLong pr ∧
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      3 * aLong ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.κ = space ∧ (∀ Nseed, S8PhysicalEntry S Nseed) ∧
      (∀ Nseed : ℕ, exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget) ∧
      aLong = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧
      0 < κres ∧ aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres ∧
      0 < c₁ ∧
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
      S.P.C.externalMass ≤ extBound ∧ S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val ∧
      (∀ i : W.weights, pr ≤ freeDimerPressure i.val ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent ∧
        3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      pr / 16 + 2 * ((2 * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 ∧
      (∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b) T twist,
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
          4 * extBound) ∧
      (∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
        ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
            (min κline S.floorRate.val) S.s.val Ci Cg) ∧
          Summable (fun x : ℤ × ℤ =>
            firstIntegrationSpatialWeight
              (((min κline S.floorRate.val) / Real.sqrt (Real.sqrt 2)) *
                Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
          ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
          4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2) ∧
      ∃ (Bmark qmark : ℝ), 0 < Bmark ∧ Bmark ≤ S.Cd.val ∧
        S.cd.val ≤ qmark ∧ qmark ≤ S.cm.val ∧
        (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
          (i : W.weights) (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          ∃ y : DressedSourceParameter S.s.val S.b,
            ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
        ((∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedNativeComparison S lo I c₁ cΓ) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  obtain ⟨sel, space, selectedCap, κres, a, p, E, c₁, hp, hE, hShort, hs, hsCap,
    ha, haShell, haExterior, hChartRate, hRateEq, hcd, hcdp, hH, hSpace, hEntry, hExit,
    haEq, hκres, hRes, hFast, hc₁, hb, hMass, hA, hExp, hReserve, hCols, hInv,
    B, q, hB, hBcd, hq, hqcm, hMarked,
    ⟨⟨lo, I, cCold, cΓ, hlo, hI, hcCold, hcΓ, _, hComparison⟩, hMatch⟩, hGuards⟩ :=
    s8Selection_exists_equalChartHalves_withNativeComparison_of_shortPackingAndStoppedPreflight
      F hF W hexistence hparity hbulk hBrouwer hPrinted H hShape principalShellRate principalScaleCap
  exact ⟨sel, space, selectedCap, κres, a, p, E, c₁, hp, hE, hShort, hs, hsCap,
    ha, haShell, haExterior, hChartRate, hRateEq, hcd, hcdp, hH, hSpace, hEntry, hExit,
    haEq, hκres, hRes, hFast, hc₁, hb, hMass, hA, hExp, hReserve, hCols, hInv,
    B, q, hB, hBcd, hq, hqcm, hMarked,
    ⟨⟨lo, I, cCold, cΓ, hlo, hI, hcCold, hcΓ, hComparison⟩, hMatch⟩, hGuards⟩

/-- Select the long-principal input on the same member as the late short packing. -/
theorem s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison_of_shortPacking
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (space : Pos) (cap κShell Ci Cg a p E η : ℝ)
      (N : ℕ) (budget : ℝ≥0) (rate : Pos),
      S8SelectedShortCaps S a p ∧
      S.H = H ∧ S.κ = space ∧ 0 < cap ∧ 0 < κShell ∧ 0 < Ci ∧ 0 < Cg ∧
      0 < p ∧ 0 < E ∧ 0 < η ∧ η ≤ p / 16 ∧
      S.s.val ≤ cap ∧ S.P.C.externalMass ≤ E ∧
      0 < a ∧ a = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧ 3 * a ≤ κShell ∧ 3 * a ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ a / 2 ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p ≤ freeDimerPressure i.val ∧
        3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        a * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β),
        let setup := sourceFastSetup (S.P.fast x.p.i) x.p.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (S.P.O x.p.i x.p.y) (vacuumPlanarSectionDiagonal (S.P.O x.p.i x.p.y) 0))
          κShell setup.s0.val Ci Cg) ∧
        setup.s0.val = S.s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖setup.y‖ ≤ 1 / 2) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (i : W.weights) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∃ y : DressedSourceParameter S.s.val S.b,
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      0 < budget ∧ rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 2)) ∧
      (∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate) ∧
      ((∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedNativeComparison S lo I c₁ cΓ) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
      (∃ hp : 0 < p, S8SelectedReceiverGuards S ⟨p, hp⟩) := by
  obtain ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, hShort,
    hH, hSpace, hCap, hκShell, hCi, hCg, hp, hE, hη, hηp, hs, hMass, ha, haEq, haShell,
    haExt, hChart, hcd, hcdp, hExp, hShell, hMarked, hTori, hBudget, hRate, hAt, hEntry,
    hpGuard, ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, _, hComparison⟩, hMatch⟩, hGuards⟩ :=
    s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison_of_shortPackingAndStoppedPreflight
      F hF W hexistence hparity hbulk hBrouwer hPrinted H hShape
  exact ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, hShort,
    hH, hSpace, hCap, hκShell, hCi, hCg, hp, hE, hη, hηp, hs, hMass, ha, haEq, haShell,
    haExt, hChart, hcd, hcdp, hExp, hShell, hMarked, hTori, hBudget, hRate, hAt, hEntry,
    ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, hComparison⟩, hMatch⟩, ⟨hpGuard, hGuards⟩⟩

end TiltedIsing.Impl.RG.Packet3
