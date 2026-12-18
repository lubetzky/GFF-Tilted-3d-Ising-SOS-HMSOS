-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalMemberCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartPackage
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeMatchedMember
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
import Mathlib.Tactic

/-! # The selected-member provider with the plane-exit chart mass of the readback rows

A rewiring of `physicalT3_nativeZeroSource_on_selectedMember_of_uvSeed_and_matchedEndpoint`
(`CommonSignedTreeTorusT3NativeZeroSourceSelectedProvider.lean`, not edited), and a replacement of the
cap `UVPlaneExitCapAtU` of a module not included in this release (not edited) by the chart mass of the
readback rows of the exit, `UVPlaneChartMassAt` (`CommonSignedTreeTorusT3UVPlaneRowChartPackage.lean`). The member is selected by
`generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs`; its constants are fixed in the order
support, rate, extBound (selector); `κ₁` (shell pairing, depends on the support); pressure `pr`, `η = pr/16`;
the chart exponent `κwork = κ + space` and the decay constant `c`, with `κwork √2 + c ≤ rate` and
`κwork + 2 c ≤ κ₁`; the radius `ρ` of the provider; and finally the scale cap `capMem`, which joins the
selector's cap. The radius `t`, the constant `aE` and the temperature constant `cm` are outputs of the
packaged theorem at the selected member; `qmark` is shrunk to `min qmark cm`.
`physicalT3_nativeZeroSource_on_selectedMember_of_uvSeed_and_matchedEndpoint_of_chartMass` has the
statement of the theorem. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped ENNReal NNReal Topology

local instance chartMassProviderOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selector package with its radius ratio retained for downstream positivity arguments. -/
theorem uvPlaneChartMassAt_exists_of_selector_with_scaleRatio
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧
    ∀ {p rate extBound ρ κ c : ℝ}, 0 < p → 0 < ρ → 0 ≤ κ → 0 ≤ c →
      κ * Real.sqrt 2 + c ≤ rate → κ + 2 * c ≤ κ₁ →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
      ∃ cap : ℝ, 0 < cap ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → P.C.externalMass ≤ extBound →
        (∀ i : W.weights, rate * Real.sqrt s.val ≤ P.C.externalExponent ∧
          rate * Real.sqrt s.val ≤ P.C.rowExponent) →
        ∃ t aE c₁ : ℝ, 0 < t ∧ 0 < aE ∧ 0 < c₁ ∧
          8 * (ρ * Real.sqrt s.val / t) < 1 ∧
          ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ c₁ → 0 ≤ Y →
            UVPlaneChartMassAt F P κ c ρ t aE Cd cd Y := by
  obtain ⟨capG, κ₁, Ci, Cg, Cp, hcapG, hκ₁, hCi, hCg, hCp, hG⟩ :=
    uvPlane_G_of_outerCorrection support hsupport
  refine ⟨κ₁, hκ₁, ?_⟩
  intro p rate extBound ρ κ c hp hρ hκ hc hκc hκ₁c hpress
  obtain ⟨s₀, hs₀, hCond⟩ := uvPlane_member_conditions (p := p) (η := p / 16) (ρ := ρ)
    (κ := κ) (c := c) (Cg := Cg) (rate := rate) (extBound := extBound)
    (by positivity) (by linarith) hρ hCg.le hκc
  refine ⟨min capG s₀, lt_min hcapG hs₀, ?_⟩
  intro s b P hs hMass hExp
  rcases isEmpty_or_nonempty W.weights with hEmpty | hne
  · let t := 8 * (ρ * Real.sqrt s.val) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hratio : 8 * (ρ * Real.sqrt s.val / t) < 1 := by
      rw [show 8 * (ρ * Real.sqrt s.val / t) =
        (8 * ρ * Real.sqrt s.val) / t by ring, div_lt_iff₀ ht]
      dsimp only [t]
      nlinarith
    refine ⟨t, 1, 1, ht, one_pos, one_pos, hratio, fun _ _ _ _ => ?_⟩
    refine Filter.Eventually.of_forall fun β => ?_
    intro D hβ ξ hξ Q i
    exact isEmptyElim i
  · obtain ⟨t, ht, hrad, hext, hrow, hratio, hgR⟩ :=
      hCond P (hs.trans (min_le_right ..)) hMass
        (hExp (Classical.choice hne)).1 (hExp (Classical.choice hne)).2
    obtain ⟨aE, c₁, haE, hc₁, hAt⟩ := uvPlaneChartMassAt_of_member F hexistence hparity P hp hpress
      hκ hc (by positivity) ht hρ hCi.le hCg.le hrad hext hrow hratio hgR
      (fun i y => hG P (hs.trans (min_le_left ..)) i y κ c hκ hc hκ₁c)
    exact ⟨t, aE, c₁, ht, haE, hc₁, hratio, fun hCd hcd hcd₁ hY => hAt hCd hcd hcd₁ hY⟩

private theorem chartMassSeed_zeroSourceInput_cons (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (e : CoefficientRgEdge) (es : SourceWord) :
    sourceInput A V (fun _ => 0) 0 (e :: es) = 0 := by
  funext n a x
  simp [sourceInput, KernelChart.measuredSource, KernelChart.sourceInput,
    sourceRGRawAdd, sourceRGRawNormalize]

private theorem chartMassSeed_zeroSourceInput_covariant (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (j : ℕ) :
    PhysicalT2SourceCovariant A.shell.p (sourceInput A V (fun _ => 0) j) := by
  induction j with
  | zero =>
    intro t e
    cases e with
    | nil =>
      intro n a x
      exact ((physicalKernelChart A false).input (PhysicalT2BulkHistory.state A V 0).1
        (PhysicalT2BulkHistory.state A V 0).2).translate n a x t
    | cons e es =>
      simp [List.map_cons, chartMassSeed_zeroSourceInput_cons, SourceRGRawTranslates]
  | succ j ih => exact sourceInput_covariant_succ A V (fun _ => 0) j ih

private theorem chartMassSeed_zeroSourceInput_summable (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (κ ρ s : ℝ) {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
    Summable (correctionSectorRow (sourceInput A V (fun _ => 0) 0) typ κ ρ s) := by
  cases m with
  | zero => omega
  | succ m =>
    have h : correctionSectorRow (sourceInput A V (fun _ => 0) 0) typ κ ρ s = 0 := by
      funext u
      simp [correctionSectorRow, correctionRelativeSourceMass, List.ofFn_succ,
        chartMassSeed_zeroSourceInput_cons]
    rw [h]
    exact summable_zero

private theorem chartMassSeed_baseReserve : (2 : ℝ)^(-(1/2 : ℝ)) ≤ 3/4 := by
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow]
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
  have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 4/3) (by norm_num : (0 : ℝ) ≤ 2)).mpr
    (by norm_num)
  linarith

/-- Select one packet member with the Exponents selector, the chart-mass cap, and the 
matched-point caps simultaneously. The chart estimate, the marked bound, and the tuned point all
refer to this same member. -/
theorem physicalT3_nativeZeroSource_on_jointMember_below_caps_and_chartMass_of_uvSeed_and_matchedEndpoint
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : ℝ) (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H)
    (capFor scaleFor degreeFor :
      {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    ∃ (support : ℝ) (hSupport : 0 < support) (floorRate : ℝ) (hFloor : 0 < floorRate)
      (extBound : ℝ) (hExtBound : 0 < extBound),
    ∃ (lo : ℝ) (hlo : 0 < lo), ∃ I c₁ cΓ : ℝ, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ (κ ρ space : ℝ) (hκ : 0 < κ) (hρ : 2 ≤ ρ) (ε : ConditionalRGDegreeParameter),
      0 < space ∧
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val ∧
    b ≤ (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val ∧
    (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val ≤ ε.val⁻¹ ∧
    P.C.externalMass ≤ extBound ∧
    (∀ i : W.weights, floorRate * Real.sqrt s.val ≤ P.C.externalExponent ∧
      floorRate * Real.sqrt s.val ≤ P.C.rowExponent) ∧
    ∃ (_pressure : VacuumPacketOneOuterPressure P ε) (a : {x : ℝ // 0 < x})
      (Bmark qmark : ℝ), floorRate * Real.sqrt s.val ≤ a.val ∧ 0 < Bmark ∧ 0 < qmark ∧
    ∃ (qmarkSelector : ℝ), 0 < qmarkSelector ∧
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
      (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i)
        sites y) a c 0 ≤ ENNReal.ofReal (coefficientRgMovingScale Bmark qmarkSelector β)) ∧
    (∃ (cdec t aE cm : ℝ), 0 < cdec ∧ 0 < t ∧ 0 < aE ∧ 0 < cm ∧ qmark ≤ cm ∧
      8 * (ρ * Real.sqrt s.val / t) < 1 ∧
      qmark = min qmarkSelector cm ∧
      ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ cm → 0 ≤ Y →
        UVPlaneChartMassAt F.D P (κ + space) cdec ρ t aE Cd cd Y) ∧
    ∃ (K M C₀ : ℝ), 1 ≤ K ∧ 0 ≤ M ∧ 0 < C₀ ∧
      (∀ (Cd cd : ℝ), K * Bmark ≤ Cd → 0 < cd → cd ≤ qmark →
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
          (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
          let δ := coefficientRgMovingScale Cd cd β
          ∃ y : DressedSourceParameter s.val b, ‖y.val‖ ≤ M * δ ∧
          ∃ hw : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
            (P.packing i) sites y) a c 0 < ⊤,
          let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
          ∃ (κFlow ρFlow : ℝ)
            (O : CoefficientRgSampledMatchedBulkFlowOutput
              (physicalNativeShellChart (movingNativeChart (P.O i y))) κFlow ρFlow),
            O.FlowIsCausal ∧ V.PhysicalReal ∧ O.initialInteraction = V ∧
              O.UniformBounds C₀ criticalHistoryExponent ∧ O.dBeta ≤ δ) ∧
    ∀ (Cd cd : ℝ), Bmark ≤ Cd → 0 < cd → cd ≤ qmark →
    ∀ (Buv rate C r Y : ℝ), 0 ≤ Buv → 0 < rate → 0 ≤ C → 0 < r → 0 ≤ Y →
    ∃ Cdet A S g Cr Cu Cq K L : ℝ, 0 < Cdet ∧ 0 ≤ A ∧ 0 < S ∧ 0 < g ∧
      S ≤ min (g/2) (g^2/8) ∧ 0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop, let Fβ := F.D.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (sites : ℕ ≃ HexCoord),
    let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
    let A₀ := movingNativeChart (P.O i y)
    let D := physicalNativeShellChart A₀
    let δ := coefficientRgMovingScale Cd cd β
    ‖y.val‖ ≤ Y * δ →
    ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
    let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
    let u := PhysicalT2BulkHistory.state A₀ V
    (∃ (κFlow ρFlow : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
      M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧ M.UniformBounds C r ∧
      M.dBeta ≤ δ) →
    (∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), Nseed ≤ T.scale → rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
        hf ▸ frame.member = y ∧
        PhysicalT3NativePreparedUVSeed Fβ β ξ.val hT G frame (P.O i y) (P.cut i) V u
          (ρ := ρ) hκ.le (by linarith) Buv rate δ) →
    let Δ := physicalT3NativeVacuumDensity Fβ β ξ.val P i y V u ρ cGram
    let setup := sourceFastSetup (P.fast i) y
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp 1
    let cLower := B⁻¹ * (g^2/8)
    let CUpper := 4 * (B * ((A + S)^2 + S) + 1)
    PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2*lo) 1 Cdet A S g Cd cd Cr Cu Cq K L N₀ ∧
      0 < cLower ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ cLower CUpper p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p := by
  obtain ⟨support, exteriorRate, extBound, hSupport, hExterior, hExtBound, hSelect⟩ :=
    generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs
      F hF W hexistence hparity hbulk
  obtain ⟨pr, hpr, hprW⟩ := freeDimerPressure_uniform_lowerBound W
  have hpressure : ∀ i : W.weights, pr ≤ freeDimerPressure i.val :=
    fun i => hprW i.val i.property
  obtain ⟨lo, hlo, κVac, I, c₁, cΓ, hκVac, hI, hc₁, hcΓ, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
      F.D hexistence hparity W support H hSupport hH hShape
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
  obtain ⟨capVac, hCapVac, hProvider⟩ := hProvider
  obtain ⟨capUV, κUV, _, cΓUV, hCapUV, hκUV, _, hcΓUV, hCold⟩ :=
    physicalT3_nativePlanarSeed_of_matchedParameter W support hSupport
  obtain ⟨κInd, hκInd, hNorm⟩ := physicalT3_nativePreparedNorm_of_matchedSeed_and_baseBudget
  obtain ⟨capShell, ηShell, κShell, ci, cg, cP, hCapShell, hηShell, hκShell, hci, hcg, hcP,
    hShell⟩ := runningShellControls_of_history_on_member support hSupport
  obtain ⟨κ₁, hκ₁, hChart⟩ :=
    uvPlaneChartMassAt_exists_of_selector_with_scaleRatio F.D hexistence hparity W support hSupport
  let cPl := min (exteriorRate/2) (κ₁/4)
  have hcPl : 0 < cPl := lt_min (by positivity) (by positivity)
  obtain ⟨capField, ηField, εHist, hCapField, hηField, hηFieldSmall, hεHist, hField⟩ :=
    fieldUnitsAt_of_member support hSupport
  obtain ⟨capGaussian, hCapGaussian, hGaussian⟩ := gaussianAt_of_caps support hSupport
  obtain ⟨κBase, hκBase, hBase⟩ := physicalT3_nativeIncomingBase_of_matchedSeed ci cg hci hcg
  let η := min ηShell ηField
  have hη : 0 < η := lt_min hηShell hηField
  let κwork0 := min (min (min κVac κInd) (min κBase (κShell/2))) (min (κUV/4) (exteriorRate/16))
  have hκwork0 : 0 < κwork0 := lt_min (lt_min (lt_min hκVac hκInd)
    (lt_min hκBase (by positivity))) (lt_min (by positivity) (by positivity))
  let κwork := min κwork0 (κ₁/2)
  have hκwork : 0 < κwork := lt_min hκwork0 (by positivity)
  have hWork0 : κwork ≤ κwork0 := min_le_left ..
  have hWork₁ : κwork ≤ κ₁/2 := min_le_right ..
  have hWorkCore : κwork ≤ min (min κVac κInd) (min κBase (κShell/2)) :=
    hWork0.trans (min_le_left ..)
  have hWorkVac : κwork ≤ κVac := (hWorkCore.trans (min_le_left ..)).trans (min_le_left ..)
  have hWorkInd : κwork ≤ κInd := (hWorkCore.trans (min_le_left ..)).trans (min_le_right ..)
  have hWorkBase : κwork ≤ κBase := (hWorkCore.trans (min_le_right ..)).trans (min_le_left ..)
  have hWorkShell : κwork ≤ κShell/2 := (hWorkCore.trans (min_le_right ..)).trans (min_le_right ..)
  have hWorkUV : κwork ≤ κUV/4 := hWork0.trans ((min_le_right ..).trans (min_le_left ..))
  have hWorkExterior : κwork ≤ exteriorRate/16 :=
    hWork0.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨cR, hcR, hNorm⟩ := hNorm κwork hκwork hWorkInd
  let Ltrim := 4*cR*jetKernelOneStepSelfConstant
  have hLtrim : 0 ≤ Ltrim := mul_nonneg (by positivity) jetKernelOneStepSelfConstant_nonneg
  let ρ := 2 + 16*Real.sqrt cΓ + 50*Real.sqrt cGram +
    16*(1+Ltrim)*Real.sqrt cg + 16*Real.sqrt cΓUV
  have hVacGram : 16*Real.sqrt cΓ ≤ ρ := by
    dsimp only [ρ]
    linarith [Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  have hGridGram : 50*Real.sqrt cGram ≤ ρ := by
    dsimp only [ρ]
    linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  have hρ : 2 ≤ ρ := by
    dsimp only [ρ]
    linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  let ρwork := (5/4)*ρ
  have hρwork : 1 ≤ ρwork := by dsimp only [ρwork]; linarith
  have hρmono : ρ ≤ ρwork := by dsimp only [ρwork]; linarith
  have hGram : 4*(Real.sqrt cg/ρwork) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
    have hReserve : 16*(1+Ltrim)*Real.sqrt cg ≤ ρ := by
      dsimp only [ρ]
      linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
    have hWeak := mul_nonneg (by positivity : 0 ≤ 16*Ltrim) (Real.sqrt_nonneg cg)
    nlinarith only [hReserve.trans hρmono, hWeak]
  have hGap : (2 : ℝ)^(-(15/16 : ℝ)) + Ltrim*(Real.sqrt cg/ρwork)^2 ≤ 7/8 := by
    have hLinear : (2 : ℝ)^(-(15/16 : ℝ)) ≤ (2 : ℝ)^(-(1/2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    let x := Real.sqrt cg/ρwork
    have hx : 0 ≤ x := by positivity
    have hx₁ : x ≤ 1 := by dsimp only [x]; linarith only [hGram]
    have hLx : Ltrim*x ≤ 1/16 := by
      dsimp only [x]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
      have hReserve : 16*(1+Ltrim)*Real.sqrt cg ≤ ρ := by
        dsimp only [ρ]
        linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
      nlinarith only [hReserve.trans hρmono, Real.sqrt_nonneg cg]
    have hSquare : Ltrim*x^2 ≤ 1/16 := calc
      _ = (Ltrim*x)*x := by ring
      _ ≤ Ltrim*x*1 := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hLtrim hx)
      _ ≤ 1/16 := by simpa using hLx
    linarith only [hSquare, hLinear, chartMassSeed_baseReserve]
  obtain ⟨cap, Cinput, Ctrim, hCap, hInput, hTrim, hNorm⟩ :=
    hNorm hρwork hci hcg hGram (by simpa only [Ltrim] using hGap)
  obtain ⟨dBase, hdBase, hBase⟩ := hBase κwork hκwork hWorkBase hρwork hη.le hεHist hGram
  let rateArg : {x : ℝ // 0 < x} := ⟨exteriorRate, hExterior⟩
  have hN4 : ∀ (sp rt : {x : ℝ // 0 < x}), ∃ S bCap degree₄ C₀ : ℝ,
      0 < S ∧ 0 < bCap ∧ 0 < degree₄ ∧ 0 < C₀ ∧ _ := fun sp rt =>
    physicalPacketFour_nativeMatchedEndpoint_on_markedMember F W hexistence hparity
      sp.val sp.property rt.val rt.property
      (physicalPacketFour_trajectoryComparison_of_proposition10 sp.val sp.property hPrinted)
      hBrouwer
  choose packetScale packetB packetDegree packetC₀ hPacketScale hPacketB hPacketDegree
    hPacketC₀ hPacketMember using hN4
  let selectorDegree :=
    (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val
  let degree := max selectorDegree (packetDegree ⟨support, hSupport⟩ rateArg)
  have hSelectorDegree : 0 < selectorDegree :=
    (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).property
  have hDegreePos : 0 < degree := lt_of_lt_of_le hSelectorDegree (le_max_left ..)
  let ε : ConditionalRGDegreeParameter :=
    ⟨(max (2*ρwork) degree + 1)⁻¹, by positivity,
      inv_lt_one_of_one_lt₀ (by linarith [le_max_left (2*ρwork) degree])⟩
  have hWideρ : 2*ρwork ≤ ε.val⁻¹ := by
    simp only [ε, inv_inv]; linarith [le_max_left (2*ρwork) degree]
  have hSelectorDegreeBound : selectorDegree ≤ ε.val⁻¹ := by
    have hd : selectorDegree ≤ degree := le_trans (le_max_left ..) (le_rfl)
    simp only [ε, inv_inv]; linarith [le_max_right (2*ρwork) degree, hd]
  have hPacketDegreeBound : packetDegree ⟨support, hSupport⟩ rateArg ≤ ε.val⁻¹ := by
    have hd : packetDegree ⟨support, hSupport⟩ rateArg ≤ degree := le_trans (le_max_right ..) (le_rfl)
    simp only [ε, inv_inv]; linarith [le_max_right (2*ρwork) degree, hd]
  have hUVGram : 4*(Real.sqrt cΓUV/(2*ρwork)) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρwork)]
    have hReserve : 16*Real.sqrt cΓUV ≤ ρ := by
      dsimp only [ρ]
      linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram,
        mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
    linarith only [hReserve.trans hρmono, hρwork]
  let capCore := min (min capVac capUV) (min capShell (min capField capGaussian))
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
  let capSelected := min (min (min (min capCore
      (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val) capMem) 1)
      (packetScale ⟨support, hSupport⟩ rateArg)
  have hCapSelected : 0 < capSelected := lt_min
    (lt_min (lt_min (lt_min hCapCore
      (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).property) hCapMem) one_pos)
    (hPacketScale ⟨support, hSupport⟩ rateArg)
  let scaleSelected := min (min (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val
    (packetB ⟨support, hSupport⟩ rateArg)) 1
  have hScaleSelected : 0 < scaleSelected := lt_min
    (lt_min (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).property
      (hPacketB ⟨support, hSupport⟩ rateArg)) one_pos
  obtain ⟨s, b, P, hs, hbSelected, hMass, hExp, hsZero, hbZero, pressure, a, σ, Bmark, qmark,
      ha, _, _,
      hBmark, hqmark, hMarked⟩ :=
    hSelect ε capSelected scaleSelected hCapSelected hScaleSelected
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
    have hOrder : Weak51.uvPlaneExitPressureOrder = chartMassProviderOrder := rfl
    rw [hOrder] at hMark
    simpa only [Q, c, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using hMark
  have hsFor : s.val ≤ (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val := by
    exact (((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans
      (min_le_left ..)).trans (min_le_right ..)
  have hbFor : b ≤ (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val :=
    (hbSelected.trans (min_le_left ..)).trans (min_le_left ..)
  have hsPacket : s.val ≤ packetScale ⟨support, hSupport⟩ rateArg :=
    hs.trans (min_le_right ..)
  have hbPacket : b ≤ packetB ⟨support, hSupport⟩ rateArg :=
    hbSelected.trans ((min_le_left ..).trans (min_le_right ..))
  have hDegree : (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ rateArg).val ≤ ε.val⁻¹ := by
    exact hSelectorDegreeBound
  have hsMem : s.val ≤ capMem :=
    ((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_right ..)
  replace hs : s.val ≤ capCore := (((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans
    (min_le_left ..)).trans (min_le_left ..)
  have hsVac : s.val ≤ capVac := (hs.trans (min_le_left ..)).trans (min_le_left ..)
  have hsUV : s.val ≤ capUV := (hs.trans (min_le_left ..)).trans (min_le_right ..)
  have hsShell : s.val ≤ capShell := (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hsField : s.val ≤ capField :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hsGaussian : s.val ≤ capGaussian :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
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
  let κ := κwork/2
  let space := κwork/2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hSpace : 0 < space := hκ
  have hWork : κ+space = κwork := by dsimp only [κ, space]; ring
  obtain ⟨t, aE, cm, ht, haE, hcm, hChartRadius, hAt⟩ := hMem P hsMem hMass hExp
  obtain ⟨K₄, M₄, hK₄, hM₄, hMatch⟩ :=
    hPacketMember ⟨support, hSupport⟩ rateArg s b P hsPacket hbPacket ε pressure a
      hPacketDegreeBound ha Bmark qmark hBmark hqmark hMarkedAll
  let C₀₄ := packetC₀ ⟨support, hSupport⟩ rateArg
  have hC₀₄ : 0 < C₀₄ := hPacketC₀ ⟨support, hSupport⟩ rateArg
  have hMatchFinal : ∀ (Cd cd : ℝ), K₄ * Bmark ≤ Cd → 0 < cd → cd ≤ min qmark cm →
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
          (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
          let δ := coefficientRgMovingScale Cd cd β
          ∃ y : DressedSourceParameter s.val b, ‖y.val‖ ≤ M₄ * δ ∧
          ∃ hw : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
            (P.packing i) sites y) a c 0 < ⊤,
          let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
          ∃ (κFlow ρFlow : ℝ)
            (O : CoefficientRgSampledMatchedBulkFlowOutput
              (physicalNativeShellChart (movingNativeChart (P.O i y))) κFlow ρFlow),
            O.FlowIsCausal ∧ V.PhysicalReal ∧ O.initialInteraction = V ∧
              O.UniformBounds C₀₄ criticalHistoryExponent ∧ O.dBeta ≤ δ := by
    intro Cd cd hCd hcd hcdMin
    exact hMatch Cd cd hCd hcd (hcdMin.trans (min_le_left ..))
  refine ⟨support, hSupport, exteriorRate, hExterior, extBound, hExtBound, lo, hlo,
    I, c₁, cΓ, hI, hc₁, hcΓ, κ, ρ, space, hκ, hρ, ε, hSpace,
    s, b, P, hsFor, hbFor, hDegree, hMass, hExp, pressure, a, Bmark, min qmark cm,
    ha, hBmark, lt_min hqmark hcm, ?_⟩
  refine ⟨qmark, ?_⟩
  constructor
  · exact hqmark
  constructor
  · exact hMarkedAll
  refine And.intro ?_ ?_
  · refine ⟨cPl, t, aE, cm, hcPl, ht, haE, hcm, min_le_right .., hChartRadius, rfl, ?_⟩
    intro Cd cd Y hCd hcd hcdc hY
    rw [hWork]
    exact hAt hCd hcd hcdc hY
  · refine Exists.intro K₄ (Exists.intro M₄ (Exists.intro C₀₄ ?_))
    refine And.intro hK₄ (And.intro hM₄ (And.intro hC₀₄ (And.intro hMatchFinal ?_)))
    intro Cd cd hCdLe hcd hcdMin Buv rate C r Y hBuv hRate hC hr hY
    have hcdLe : cd ≤ qmark := hcdMin.trans (min_le_left ..)
    have hCd : 0 < Cd := hBmark.trans_le hCdLe
    obtain ⟨Bseed, hSeed, hCold⟩ :=
      hCold P hsUV ε a κWide (2*ρwork) Cd cd Y hκWide
        (hκWideLe.trans (by linarith only [hWorkUV])) hUVSpace (by positivity) hWideρ
        (by linarith only [chartMassSeed_baseReserve, hUVGram]) hCd hcd hY
    let Btrim := 1 + Ctrim*Bseed + (6*ρwork^2+ρwork^4)*(2*C)
    have hBtrim : 0 < Btrim := by dsimp only [Btrim]; positivity
    let M := Bseed + (6*ρwork^2+ρwork^4)*(2*C) + Btrim
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    obtain ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, hProvider⟩ :=
      hProvider P hsVac hsZero hbZero κ ρ space M Buv rate hκ hρ hSpace
        (by rw [hWork]; exact hWorkVac) hM hBuv hRate hVacGram hGridGram Cd cd hCd hcd
    refine ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, ?_⟩
    let Bbase := 1 + Bseed + 2*C
    have hBbase : 0 < Bbase := by dsimp only [Bbase]; positivity
    have hDecay := firstBulkRate_tendsto_zero Cd cd hcd
    filter_upwards [hProvider, hCold, hMarked, eventually_ge_atTop (0 : ℝ),
      hDecay.eventually_le_const (div_pos hCap hBtrim),
      hDecay.eventually_le_const (div_pos (show 0 < (6*ρwork^2+ρwork^4)*εHist by positivity) hBtrim),
      hDecay.eventually_le_const (div_pos hcg (show 0 < ci*(Cinput*Bseed) by positivity)),
      hDecay.eventually_le_const (div_pos hdBase hBbase),
      hDecay.eventually_le_const (lt_min one_pos (div_pos hη (show 0 < C+1 by positivity)))]
      with β hProvider hCold hMarked hβ₀ hCapδ hεδ hSmallδ hBaseδ hRatioδ
    intro Fβ hβ Nseed
    obtain ⟨N₀, hN₀, hProvider⟩ := hProvider hβ Nseed
    refine ⟨N₀, hN₀, ?_⟩
    intro ξ i y sites hξ Q c w A₀ D δ hy
    have hδ : 0 < δ := mul_pos hCd (Real.exp_pos _)
    obtain ⟨hβ', hMarked⟩ := hMarked
    have hMark := (hMarked ξ i y sites).1 0 (by positivity)
    have hMark' : firstBulkSourceMarkedNorm w a c 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale Bmark qmark β) := by
      have hOrder : Weak51.uvPlaneExitPressureOrder = chartMassProviderOrder := rfl
      rw [hOrder] at hMark
      simpa only [w, c, Q, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using hMark
    have hColdMark : firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal δ := by
      refine hMark'.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [δ, coefficientRgMovingScale]
      have hPower : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
      exact mul_le_mul hCdLe (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hcdLe hPower])) (Real.exp_pos _).le hCd.le
    obtain ⟨hw, hWide⟩ := hCold Q i y sites hy hColdMark
    refine ⟨hw, ?_⟩
    intro V u hMatch hUV
    let source : PosWord → Raw := fun _ => 0
    have shell (j : ℕ) (hIn : IncomingBudget A₀ V source κwork ρwork ci cg η εHist j) :
        BulkShellControlAt A₀ V κwork ci cg cP j := by
      have ⟨hLine, hMerger⟩ := hShell P hsShell i y V j κwork hκwork.le
        (by linarith only [hWorkShell, hκShell]) (fun k => (hIn.1 k).1.trans (min_le_left ..))
      have ⟨hUnits, hDiv⟩ := hField W s b P hsField i y j V
        (fun k => ⟨(hIn.1 k).1.trans (min_le_right ..), (hIn.1 k).2⟩)
      exact ⟨hLine, hMerger, hUnits, hDiv⟩
    have hHistory : IncomingHistoryControls A₀ V source κwork ρwork ci cg cP η εHist := by
      refine ⟨shell, ?_, chartMassSeed_zeroSourceInput_covariant A₀ V⟩
      intro T G selected j hSelected hIn
      apply hGaussian W s b P hsGaussian i y G j V ?_ selected hSelected
      intro k
      refine Fin.lastCases ?_ (fun t => ?_) k
      · have hDiv := (shell j hIn).2.2.2
        change ‖1 + KernelChart.z (PhysicalT2BulkHistory.state A₀ V (j+1)).1 - 1‖ ≤ 1/96 at hDiv
        rw [add_sub_cancel_left] at hDiv
        exact hDiv.trans (by norm_num)
      · change ‖(((physicalKernelChart A₀ false).referenceAdvance (physicalT2ReferenceScalar A₀)
            (PhysicalT2BulkHistory.state A₀ V j)).1 t.castSucc).2‖ ≤ 1/4
        rw [KernelChart.referenceAdvance_castSucc]
        exact ((hIn.1 t).1.trans ((min_le_right ..).trans hηFieldSmall)).trans (by norm_num)
    have hShellWide : SourceRGShellBounds D 0 (Real.sqrt 2*κwork) ci cg (PhysicalT2BulkHistory.shells A₀ V 0) :=
      (hShell P hsShell i y V 0 (Real.sqrt 2*κwork) (by positivity)
        (by nlinarith only [mul_le_mul_of_nonneg_right hRoot hκwork.le, hWorkShell])
        (fun _ => by change ‖(0 : ℂ)‖ ≤ ηShell; simpa only [norm_zero] using hηShell.le)).1
    obtain ⟨κFlow, ρFlow, flow, hCausal, hReal, hSame, hBounds, hFlowδ⟩ := hMatch
    have hRatio : C*flow.dBeta^2 ≤ η := calc
      _ ≤ C*δ^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ flow.dBeta_pos.le hFlowδ 2) hC
      _ ≤ (C+1)*δ := by
        have hδ₁ : δ ≤ 1 := (min_le_left .. : min 1 (η/(C+1)) ≤ 1).trans' hRatioδ
        have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le hδ₁) hC
        nlinarith only [h, hδ]
      _ ≤ η := (le_div_iff₀' (by positivity : 0 < C+1)).mp (hRatioδ.trans (min_le_right ..))
    have hSmall : (ci/cg)*(Cinput*(Bseed*δ)) ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < ci*(Cinput*Bseed) by positivity)).mp hSmallδ
      rw [div_mul_eq_mul_div, div_le_iff₀ hcg, one_mul]
      change δ * (ci * (Cinput * Bseed)) ≤ cg at h
      convert h using 1
      ring
    have hLocalTrim : (6*ρwork^2+ρwork^4)*(2*C) ≤ Btrim := by
      dsimp only [Btrim]
      linarith only [mul_nonneg hTrim.le hSeed.le]
    have hSeedTrim : Ctrim*Bseed ≤ Btrim := by
      dsimp only [Btrim]
      linarith only [show 0 ≤ (6*ρwork^2+ρwork^4)*(2*C) by positivity]
    have hBaseLocal : 2*(C*flow.dBeta) ≤ Bbase*δ := by
      have h := mul_le_mul_of_nonneg_left hFlowδ (show 0 ≤ 2*C by positivity)
      dsimp only [Bbase]
      nlinarith only [h, mul_pos hSeed hδ, hδ]
    have hBaseWide := hWide.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show Bseed ≤ Bbase by dsimp only [Bbase]; linarith) hδ.le))
    have hBaseInput : ∀ j ≤ 1, IncomingBudget A₀ V source κwork ρwork ci cg η εHist j :=
      hBase (x := Bbase*δ) (mul_pos hBbase hδ) ((le_div_iff₀' hBbase).mp hBaseδ)
        A₀ V source cP flow hCausal hReal hSame hBounds hr hBaseLocal hRatio hHistory hShellWide
        hBaseWide (fun _ hm typ => chartMassSeed_zeroSourceInput_summable A₀ V κwork ρwork _ hm typ)
    have hInput := hNorm hδ hSeed.le hBtrim hC hr
      ((le_div_iff₀' hBtrim).mp hCapδ) ((le_div_iff₀' hBtrim).mp hεδ)
      hLocalTrim hSeedTrim hSmall A₀ V source flow hCausal hReal hSame hBounds hFlowδ hRatio
      hHistory hBaseInput hShellWide hWide
    exact hProvider ξ.val hξ i y V u (PhysicalT3ReferenceHistory.generated A₀ V)
      (by simpa only [hWork, ρwork] using hInput) hUV
  

end TiltedIsing.Impl.RG.Packet3
