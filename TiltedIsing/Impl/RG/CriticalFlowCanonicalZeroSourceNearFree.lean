-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMemberMatch
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalMember
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPressureApproximation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedProvider
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePlanarSeed
import all TiltedIsing.Impl.RG.CriticalFlowCanonicalMember
import all TiltedIsing.Impl.RG.CriticalFlowMemberMatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedBase
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.CriticalFlowCanonicalVacuumPressure
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Near-free native canonical normalization at every active coefficient parameter -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal Topology

local instance packetFiveCanonicalNearFreeWindowsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

private theorem packetFiveCanonicalNearFree_reserves
    (cΓ cGram cΓP Ltrim cg cΓUV degreeMatch : ℝ)
    (hLtrim : 0 ≤ Ltrim) (hDegreeMatch : 0 < degreeMatch) :
    ∃ (ρ : ℝ) (ε : ConditionalRGDegreeParameter),
      16*Real.sqrt cΓ ≤ ρ ∧ 50*Real.sqrt cGram ≤ ρ ∧ 50*Real.sqrt cΓP ≤ ρ ∧ 2 ≤ ρ ∧
      let ρwork := (5/4)*ρ
      1 ≤ ρwork ∧ ρ ≤ ρwork ∧
      4*(Real.sqrt cg/ρwork) ≤ 1/4 ∧
      (2 : ℝ)^(-(15/16 : ℝ)) + Ltrim*(Real.sqrt cg/ρwork)^2 ≤ 7/8 ∧
      2*ρwork ≤ ε.val⁻¹ ∧ degreeMatch ≤ ε.val⁻¹ ∧
      4*(Real.sqrt cΓUV/(2*ρwork)) ≤ 1/4 := by
  let ρ := 2 + 16*Real.sqrt cΓ + 50*Real.sqrt cGram + 50*Real.sqrt cΓP +
    16*(1+Ltrim)*Real.sqrt cg + 16*Real.sqrt cΓUV
  have hVacGram : 16*Real.sqrt cΓ ≤ ρ := by
    dsimp only [ρ]
    linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  have hGridGram : 50*Real.sqrt cGram ≤ ρ := by
    dsimp only [ρ]
    linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  have hPressureGram : 50*Real.sqrt cΓP ≤ ρ := by
    dsimp only [ρ]
    linarith only [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  have hρ : 2 ≤ ρ := by
    dsimp only [ρ]
    linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  let ρwork := (5/4)*ρ
  have hρwork : 1 ≤ ρwork := by dsimp only [ρwork]; linarith only [hρ]
  have hρmono : ρ ≤ ρwork := by dsimp only [ρwork]; linarith only [hρ]
  have hGram : 4*(Real.sqrt cg/ρwork) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
    have hReserve : 16*(1+Ltrim)*Real.sqrt cg ≤ ρ := by
      dsimp only [ρ]
      linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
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
        linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
      nlinarith only [hReserve.trans hρmono, Real.sqrt_nonneg cg]
    have hSquare : Ltrim*x^2 ≤ 1/16 := calc
      _ = (Ltrim*x)*x := by ring
      _ ≤ Ltrim*x*1 := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hLtrim hx)
      _ ≤ 1/16 := by simpa using hLx
    linarith only [hSquare, hLinear, nativeSeed_baseReserve]
  let ε : ConditionalRGDegreeParameter :=
    ⟨(2*ρwork+degreeMatch+1)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith only [hρwork, hDegreeMatch])⟩
  have hWideρ : 2*ρwork ≤ ε.val⁻¹ := by dsimp [ε]; rw [inv_inv]; linarith only [hDegreeMatch]
  have hDegree : degreeMatch ≤ ε.val⁻¹ := by dsimp [ε]; rw [inv_inv]; linarith only [hρwork]
  have hUVGram : 4*(Real.sqrt cΓUV/(2*ρwork)) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρwork)]
    have hReserve : 16*Real.sqrt cΓUV ≤ ρ := by
      dsimp only [ρ]
      linarith only [Real.sqrt_nonneg cΓP, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram,
        mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
    linarith only [hReserve.trans hρmono, hρwork]
  exact ⟨ρ, ε, hVacGram, hGridGram, hPressureGram, hρ, hρwork, hρmono, hGram, hGap,
    hWideρ, hDegree, hUVGram⟩

/-- The native two-sided normalization and full complex boundary product
hold at every active coefficient parameter on the common compact weights.
The exact-zero guards, Brouwer match and zero-source receiving windows refer
to the same member and compensated history. The pressure is uniformly
within the prescribed error of the free pressure at the original weights
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). Uses the honeycomb-parity, free-liquid and GMT17 inputs. -/
theorem physicalPacketFive_canonicalZeroSourceNearFree_of_externalInputs_and_uvWindows
    {L : Type} (l : Filter L) [l.NeBot]
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (H : ℝ) (hH : 0 < H) (hShape : F.shapeConstant ≤ H)
    (εP : ℝ) (hεP : 0 < εP) :
    ∃ support > 0, ∃ lo > 0, ∃ I c₁ cΓ : ℝ, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ (κ ρ space : ℝ) (hκ : 0 < κ) (hρ : 2 ≤ ρ) (ε : ConditionalRGDegreeParameter),
      0 < space ∧
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    (∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) ∧
    (∀ i, b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) ∧
    ∃ (_pressure : VacuumPacketOneOuterPressure P ε) (a : {x : ℝ // 0 < x})
      (Cd cd C r Y : ℝ), 0 < Cd ∧ 0 < cd ∧ 0 < C ∧ 0 < r ∧ 0 < Y ∧
    ∀ (Buv rate : ℝ), 0 ≤ Buv → 0 < rate →
    ∃ Cdet A S g Cr Cu Cq K L : ℝ, 0 < Cdet ∧ 0 ≤ A ∧ 0 < S ∧ 0 < g ∧
      S ≤ min (g/2) (g^2/8) ∧ 0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.parameterRange) (i : W.weights) (sites : ℕ ≃ HexCoord),
    let hξ := coefficientRgMemSliceParameterRange F ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    let δ := coefficientRgMovingScale Cd cd β
    ∃ (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (hw : firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤),
    let A₀ := movingNativeChart (P.O i y)
    let D := physicalNativeShellChart A₀
    let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
    let u := PhysicalT2BulkHistory.state A₀ V
    ‖y.val‖ ≤ Y * δ ∧
    (∃ (κFlow ρFlow : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
      M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧ M.UniformBounds C r ∧
      M.dBeta ≤ δ) ∧
    (∀ (hS8Preprojection :
      ∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), Nseed ≤ T.scale → rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
        hf ▸ frame.member = y ∧
        PhysicalT3NativeUVReceivingWindows l Fβ β ξ.val hT G frame (P.O i y) (P.cut i) V
          (sourceFastSetup (P.fast i) y)
          (ρ := ρ) hκ.le (by linarith) Buv rate δ),
    let Δ := physicalT3NativeVacuumDensity Fβ β ξ.val P i y V u ρ cGram
    let setup := sourceFastSetup (P.fast i) y
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp 1
    let cLower := B⁻¹ * (g^2/8)
    let CUpper := 4 * (B * ((A + S)^2 + S) + 1)
    (PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2*lo) 1 Cdet A S g Cd cd Cr Cu Cq K L N₀ ∧
      0 < cLower ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ cLower CUpper p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p) ∧
      |p - Real.log i.val.a - freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP) := by
  obtain ⟨support, exteriorRate, hSupport, hExterior, hSelect⟩ :=
    physicalPacketFive_canonicalMember_of_externalInputs F W hexistence hparity
  obtain ⟨capPress, hCapPress, hPress⟩ := physicalPacketFive_canonicalPressureApproximation_of_preparedBounds
    F W hexistence hparity support εP hSupport hεP
  obtain ⟨capPShell, ePressure, κPressure, _, c₁P, cΓP, hCapPShell, hePressure, hκPressure, _,
    hc₁P, hcΓP, hPShell⟩ := physicalT3_nativeBulkShells_of_quarticBound support hSupport
  let carrier : Family := ⟨F, F.parameterRange, Set.Subset.rfl, none⟩
  obtain ⟨lo, hlo, κVac, I, c₁, cΓ, hκVac, hI, hc₁, hcΓ, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
      F hexistence hparity W support H hSupport hH hShape
  obtain ⟨capMatch, degreeMatch, hCapMatch, hDegreeMatch, hMatch⟩ :=
    physicalPacketFive_match_on_member_of_markedMass carrier W support exteriorRate hSupport hExterior
      hexistence hparity hBrouwer hPrinted
  obtain ⟨capWindow, hCapWindow, hReceive⟩ :=
    physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows l F hexistence hparity W
      hSupport hH hlo
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
  obtain ⟨capVac, hCapVac, hProvider⟩ := hProvider
  obtain ⟨capUV, κUV, _, cΓUV, hCapUV, hκUV, _, hcΓUV, hCold⟩ :=
    physicalT3_nativePlanarSeed_of_matchedParameter W support hSupport
  obtain ⟨κInd, hκInd, hNorm⟩ := physicalT3_nativePreparedNorm_of_matchedSeed_and_baseBudget
  obtain ⟨capShell, ηShell, κShell, ci, cg, cP, hCapShell, hηShell, hκShell, hci, hcg, _,
    hShell⟩ := runningShellControls_of_history_on_member support hSupport
  obtain ⟨capField, ηField, εHist, hCapField, hηField, hηFieldSmall, hεHist, hField⟩ :=
    fieldUnitsAt_of_member support hSupport
  obtain ⟨capGaussian, hCapGaussian, hGaussian⟩ := gaussianAt_of_caps support hSupport
  obtain ⟨κBase, hκBase, hBase⟩ := physicalT3_nativeIncomingBase_of_matchedSeed ci cg hci hcg
  let η := min ηShell ηField
  have hη : 0 < η := lt_min hηShell hηField
  let κwork := min (min (min κVac κInd) (min κBase (κShell/2)))
    (min (min (κUV/4) (exteriorRate/16)) κPressure)
  have hWorkPressure : κwork ≤ κPressure := (min_le_right ..).trans (min_le_right ..)
  have hκwork : 0 < κwork := lt_min (lt_min (lt_min hκVac hκInd)
    (lt_min hκBase (by positivity))) (lt_min (lt_min (by positivity) (by positivity)) hκPressure)
  have hWorkCore : κwork ≤ min (min κVac κInd) (min κBase (κShell/2)) := min_le_left ..
  have hWorkVac : κwork ≤ κVac := (hWorkCore.trans (min_le_left ..)).trans (min_le_left ..)
  have hWorkInd : κwork ≤ κInd := (hWorkCore.trans (min_le_left ..)).trans (min_le_right ..)
  have hWorkBase : κwork ≤ κBase := (hWorkCore.trans (min_le_right ..)).trans (min_le_left ..)
  have hWorkShell : κwork ≤ κShell/2 := (hWorkCore.trans (min_le_right ..)).trans (min_le_right ..)
  have hWorkUV : κwork ≤ κUV/4 := ((min_le_right ..).trans (min_le_left ..)).trans (min_le_left ..)
  have hWorkExterior : κwork ≤ exteriorRate/16 :=
    ((min_le_right ..).trans (min_le_left ..)).trans (min_le_right ..)
  obtain ⟨cR, hcR, hNorm⟩ := hNorm κwork hκwork hWorkInd
  let Ltrim := 4*cR*jetKernelOneStepSelfConstant
  have hLtrim : 0 ≤ Ltrim := mul_nonneg (by positivity) jetKernelOneStepSelfConstant_nonneg
  obtain ⟨ρ, ε, hVacGram, hGridGram, hPressureGram, hρ, hρwork, hρmono, hGram, hGap,
    hWideρ, hDegree, hUVGram⟩ :=
    packetFiveCanonicalNearFree_reserves cΓ cGram cΓP Ltrim cg cΓUV degreeMatch hLtrim hDegreeMatch
  let ρwork := (5/4)*ρ
  have hρpos : 0 < ρ := (by norm_num : (0 : ℝ) < 2).trans_le hρ
  have hρworkPos : 0 < ρwork := zero_lt_one.trans_le hρwork
  obtain ⟨cap, Cinput, Ctrim, hCap, hInput, hTrim, hNorm⟩ :=
    hNorm hρwork hci hcg hGram (by simpa only [Ltrim] using hGap)
  obtain ⟨dBase, hdBase, hBase⟩ := hBase κwork hκwork hWorkBase hρwork hη.le hεHist hGram
  let capCore := min (min capVac capUV) (min capShell (min capField capGaussian))
  have hCapCore : 0 < capCore :=
    lt_min (lt_min hCapVac hCapUV) (lt_min hCapShell (lt_min hCapField hCapGaussian))
  have hCapExtra := lt_min hCapMatch (lt_min hCapWindow (lt_min hCapPress hCapPShell))
  obtain ⟨s, b, P, hs, hb, hsZero, hbZero, pressure, a, σ, Cd, cd, ha, _, _, hCd, hcd, hMarked⟩ :=
    hSelect ε (min capCore (min capMatch (min capWindow (min capPress capPShell)))) (min 1 capPress)
      (lt_min hCapCore hCapExtra) (lt_min one_pos hCapPress)
  have hsExtra := hs.trans (min_le_right ..)
  have hsPressure : s.val ≤ capPress :=
    ((hsExtra.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hsPShell : s.val ≤ capPShell :=
    ((hsExtra.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  replace hs : s.val ≤ capCore := hs.trans (min_le_left ..)
  obtain ⟨C, Y, hC, hY, hMatch⟩ :=
    hMatch P (hsExtra.trans (min_le_left ..)) (hb.trans (min_le_left ..)) ε hDegree pressure a ha Cd cd hCd hcd
  let r := criticalHistoryExponent
  have hr : 0 < r := by dsimp [r, criticalHistoryExponent]; norm_num
  have hsVac : s.val ≤ capVac := (hs.trans (min_le_left ..)).trans (min_le_left ..)
  have hsUV : s.val ≤ capUV := (hs.trans (min_le_left ..)).trans (min_le_right ..)
  have hsShell : s.val ≤ capShell := (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hsField : s.val ≤ capField :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hsGaussian : s.val ≤ capGaussian :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  have hRoot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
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
  refine ⟨support, hSupport, lo, hlo, I, c₁, cΓ, hI, hc₁, hcΓ, κ, ρ, space, hκ, hρ, ε, hSpace,
    s, b, P, hsZero, hbZero, pressure, a, Cd, cd, C, r, Y, hCd, hcd, hC, hr, hY, ?_⟩
  intro Buv rate hBuv hRate
  have hReceive := hReceive P ((hsExtra.trans (min_le_right ..)).trans (min_le_left ..)) hκ.le
    hρpos Buv rate
  obtain ⟨Bseed, hSeed, hCold⟩ :=
    hCold P hsUV ε a κWide (2*ρwork) Cd cd Y hκWide
      (hκWideLe.trans (by linarith only [hWorkUV])) hUVSpace (by positivity) hWideρ
      (by linarith only [nativeSeed_baseReserve, hUVGram]) hCd hcd hY.le
  let Btrim := 1 + Ctrim*Bseed + (6*ρwork^2+ρwork^4)*(2*C)
  have hBtrim : 0 < Btrim := by dsimp only [Btrim]; positivity
  let M := Bseed + (6*ρwork^2+ρwork^4)*(2*C) + Btrim
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, hProvider⟩ :=
    hProvider P hsVac hsZero hbZero κ ρ space M Buv rate hκ hρ hSpace
      (by rw [hWork]; exact hWorkVac) hM hBuv hRate hVacGram hGridGram Cd cd hCd hcd
  refine ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, ?_⟩
  have hPressureReserve : 4 * ((5/4 : ℝ) * Real.sqrt cΓP / ρ) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hρpos]
    nlinarith only [hPressureGram, Real.sqrt_nonneg cΓP]
  have hPress := hPress P hsPressure (hb.trans (min_le_right ..)) κwork ρ c₁P cΓP cΓP M Cd cd Y
    hκwork hρpos hc₁P.le hcΓP le_rfl hM hCd hcd hY hPressureReserve
  have hGramPos : 0 < cGram := hcΓ.trans_le (le_max_left _ _)
  let mPressure := 24 * M / ρwork^4
  have hmPressure : 0 ≤ mPressure := by dsimp only [mPressure]; positivity
  let Bbase := 1 + Bseed + 2*C
  have hBbase : 0 < Bbase := by dsimp only [Bbase]; positivity
  have hDecay := firstBulkRate_tendsto_zero Cd cd hcd
  filter_upwards [hProvider, hCold, hMarked, hMatch, hReceive, hPress,
    hDecay.eventually_le_const (div_pos hePressure (show 0 < mPressure+1 by positivity)),
    hDecay.eventually_le_const (div_pos hCap hBtrim),
    hDecay.eventually_le_const (div_pos (show 0 < (6*ρwork^2+ρwork^4)*εHist by positivity) hBtrim),
    hDecay.eventually_le_const (div_pos hcg (show 0 < ci*(Cinput*Bseed) by positivity)),
    hDecay.eventually_le_const (div_pos hdBase hBbase),
    hDecay.eventually_le_const (lt_min one_pos (div_pos hη (show 0 < C+1 by positivity)))]
    with β hProvider hCold hMarked hMatch hReceive hPress hPressureδ hCapδ hεδ hSmallδ hBaseδ hRatioδ
  intro Fβ hβ Nseed
  let δ := coefficientRgMovingScale Cd cd β
  have hδ : 0 < δ := mul_pos hCd (Real.exp_pos _)
  obtain ⟨Nuv, hReceive⟩ := hReceive hβ δ hδ
  obtain ⟨N₀, hN₀, hProvider⟩ := hProvider hβ (max Nseed Nuv)
  refine ⟨N₀, (le_max_left ..).trans hN₀, ?_⟩
  intro ξ i sites hξ Q c
  have hMark (y : DressedSourceParameter s.val b) :
      firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤
          ENNReal.ofReal δ := by
    have h := (hMarked hβ ξ.val ξ.property i y sites).1 0 (by positivity)
    have hOrder : Weak51.packetFiveCanonicalPressureOrder = packetFiveCanonicalNearFreeWindowsOrder := rfl
    rw [hOrder] at h
    simpa only [c, Q, δ, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using h
  obtain ⟨y, hw, hy, hMatch⟩ := hMatch hβ ξ i sites hMark
  obtain ⟨_, hWide⟩ := hCold Q i y sites hy (hMark y)
  refine ⟨y, hw, ?_⟩
  intro A₀ D V u
  refine ⟨hy, hMatch, ?_⟩
  intro hWindows
  let source : PosWord → Raw := fun _ => 0
  have shell (j : ℕ) (hIn : IncomingBudget A₀ V source κwork ρwork ci cg η εHist j) :
      BulkShellControlAt A₀ V κwork ci cg cP j := by
    have ⟨hLine, hMerger⟩ := hShell P hsShell i y V j κwork hκwork.le
      (by linarith only [hWorkShell, hκShell]) (fun k => (hIn.1 k).1.trans (min_le_left ..))
    have ⟨hUnits, hDiv⟩ := hField W s b P hsField i y j V
      (fun k => ⟨(hIn.1 k).1.trans (min_le_right ..), (hIn.1 k).2⟩)
    exact ⟨hLine, hMerger, hUnits, hDiv⟩
  have hHistory : IncomingHistoryControls A₀ V source κwork ρwork ci cg cP η εHist := by
    refine ⟨shell, ?_, nativeSeed_zeroSourceInput_covariant A₀ V⟩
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
    _ ≤ C*δ^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ flow.dBeta_pos.le hFlowδ 2) hC.le
    _ ≤ (C+1)*δ := by
      have hδ₁ : δ ≤ 1 := (min_le_left .. : min 1 (η/(C+1)) ≤ 1).trans' hRatioδ
      have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le hδ₁) hC.le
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
  have hWideSeed : V.normAt κWide (2*ρwork) (infraredScale D.shell 0) ≤
      ENNReal.ofReal (Bseed*δ) := hWide
  have hBaseWide : V.normAt κWide (2*ρwork) (infraredScale D.shell 0) ≤
      ENNReal.ofReal (Bbase*δ) := by
    refine hWideSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hδ.le))
    dsimp only [Bbase]
    linarith only [hC]
  have hBaseInput : ∀ j ≤ 1, IncomingBudget A₀ V source κwork ρwork ci cg η εHist j :=
    hBase (x := Bbase*δ) (mul_pos hBbase hδ) ((le_div_iff₀' hBbase).mp hBaseδ)
      A₀ V source cP flow hCausal hReal hSame hBounds hr hBaseLocal hRatio hHistory hShellWide
      hBaseWide (fun _ hm typ => nativeSeed_zeroSourceInput_summable A₀ V κwork ρwork _ hm typ)
  have hInput (j : ℕ) : (PhysicalT2BulkHistory.input A₀ V j).normAt κwork ρwork
      (infraredScale D.shell j) ≤ ENNReal.ofReal (M*δ) :=
    hNorm hδ hSeed.le hBtrim hC.le hr
    ((le_div_iff₀' hBtrim).mp hCapδ) ((le_div_iff₀' hBtrim).mp hεδ)
    hLocalTrim hSeedTrim hSmall A₀ V source flow hCausal hReal hSame hBounds hFlowδ hRatio
    hHistory hBaseInput hShellWide hWideSeed j
  have h₀ : (PhysicalT2BulkHistory.input A₀ V 0).FiniteAt κ ρ (infraredScale D.shell 0) := by
    have hs₀ : 0 ≤ infraredScale D.shell 0 := by
      exact (div_pos D.shell.dStar.property (by positivity)).le
    have hκle : κ ≤ κwork := div_le_self hκwork.le one_le_two
    have hFin : (PhysicalT2BulkHistory.input A₀ V 0).FiniteAt κwork ρwork (infraredScale D.shell 0) :=
      (hInput 0).trans_lt ENNReal.ofReal_lt_top
    exact hFin.of_smallerWeights hs₀ hκle ((by norm_num : (0 : ℝ) ≤ 2).trans hρ) hρmono
  have hHist := PhysicalT3ReferenceHistory.generated A₀ V
  have hNear :
      |(hmsosTunedDressedPressure (sourceFastSetup (P.fast i) y) +
          (physicalT3NativeVacuumDensity Fβ β ξ.val P i y V u ρ cΓP).re) - Real.log i.val.a -
        freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP := by
    as_aux_lemma =>
      have heBound : mPressure * δ ≤ ePressure :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans
          ((le_div_iff₀' (by positivity : 0 < mPressure+1)).mp hPressureδ)
      obtain ⟨he, hQuartic⟩ := hHist.quartic_le_of_inputNorm hκwork hρworkPos hM hδ.le
        (fun j => (hInput j).trans_lt ENNReal.ofReal_lt_top)
        (fun j => ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM hδ.le) (hInput j))
      obtain ⟨_, hShellP, _⟩ :=
        hPShell P hsPShell i y V u hHist (mPressure * δ) κwork he heBound hκwork.le hWorkPressure hQuartic
      exact hPress hβ ξ.val hξ Q i y hy V u hHist hShellP hInput
  refine ⟨?_, ?_⟩
  swap
  · change |(hmsosTunedDressedPressure (sourceFastSetup (P.fast i) y) +
        (physicalT3NativeVacuumDensity Fβ β ξ.val P i y V u ρ cGram).re) - Real.log i.val.a -
      freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP
    rw [physicalT3_nativeVacuumDensity_gram Fβ β ξ.val P i y V u hρpos hGramPos hcΓP]
    exact hNear
  apply hProvider ξ.val hξ i y V u hHist
    (by simpa only [hWork, ρwork] using hInput)
  intro T hT hN hShapeT G hTwist
  obtain ⟨frame, hf, hyf, windows⟩ :=
    hWindows hT ((le_max_left ..).trans hN) hShapeT G hTwist
  obtain ⟨rUV, plane, row, window, hrUV, hPlane, hLimit, hBal, hRead, hMass⟩ := windows h₀
  exact ⟨frame, hf, hyf, hReceive ξ.val hξ Q i y hT ((le_max_right ..).trans hN) hShapeT
    G hTwist frame hf hyf rUV hrUV V u h₀ plane row window hPlane hLimit hBal hRead hMass⟩

end TiltedIsing.Impl.RG.Packet3
