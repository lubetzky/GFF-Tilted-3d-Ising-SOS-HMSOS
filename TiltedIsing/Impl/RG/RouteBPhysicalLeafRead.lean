-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalOrdinaryActions
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYDiscVacuumRead
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorSlots
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYInitialColorDisc
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningDiscSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor

/-! # Physical Item 5 calibration from the common running disc -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height
open scoped ENNReal NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- On one trajectory the corrected endpoint initializes and the
ordinary causal caps pay the action and degree reserves of its successor.
The running disc and its ordinary Wick budget use the same support radii. -/
theorem p8YPhysical_item5Read_of_causalCaps_and_commonDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched)
      {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
      (C : JetFlowConstants) {BF M K cPlanar Cp u R B : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0},
    C.κ ≤ cap → 0 < Cp → 0 ≤ u → M * d ≤ u → C.c₁ / C.cΓ * u ≤ 1 / 4 →
    Packet8SelectedCausalFlowCaps T C BF M K cPlanar Cp →
    P8RunningDisc T C.κ C.ρ R B r →
    (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
      (T.prescription.normalization j) (r E)) →
    (∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0) →
    2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * B) ≤ 1 / 4 →
    ∀ j i t p v, HasSum (fun z : ℤ × ℤ =>
      heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) v →
      p180Item5Read 1 (packet8NativeRunYPhysical T) j i t p v := by
  obtain ⟨cap, hcap, hSuccessor⟩ := p8YColorInductionSuccessorAt_of_runningDisc_and_ordinaryReserves T
  refine ⟨cap, hcap, ?_⟩
  intro hT a c K₀ σ hCorr hσ C BF M K cPlanar Cp u R B r hκCap hCp hu hCold hSmall
    hCaps hDisc hPack hWick hShellAnalytic hCap
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hPos : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hB : 0 < B := hDisc.2.1
  have hActions := p8YPhysical_ordinaryActions_of_causalCaps T hT C hCaps hu hCold
    (hSmall.trans (by norm_num))
  obtain ⟨_, hs, hRatio, hShell, _, hPoint, _⟩ := hCaps
  let s := infraredScale T.native.shell
  let P j := let Y := (packet8NativeRunYPhysical T).toPrimitive
    (physicalKernelChart (movingNativeChart T.outer) false).input (Y.state j).1 (Y.state j).2
  let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
  let A := T.prescription.normalization
  have hFin (j : ℕ) : (P j).FiniteAt C.κ C.ρ (s j) ∧ (V j).FiniteAt C.κ C.ρ (s j) :=
    ⟨(hActions j).1.trans_lt ENNReal.ofReal_lt_top, (hActions j).2.1.trans_lt ENNReal.ofReal_lt_top⟩
  have hP (j : ℕ) : C.c₁ / C.cΓ * ((P j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hu (hActions j).1) hPos).trans hSmall
  have hV (j : ℕ) : C.c₁ / C.cΓ * ((V j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hu (hActions j).2.1) hPos).trans hSmall
  have H (j : ℕ) := (hShell j).2.2
  have hPoint' (j : ℕ) (l m : JetLeg × Pt) :
      ‖(sourceRGPairing T.native T.shells j).value l m‖ *
        jetKernelOneStepLineWeight C.κ (s j) (l.2 - m.2) ≤
        Cp * (s j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
    have hValue := (sourceRGPairing T.native T.shells j).translate (-m.2) l m
    simp only [← sub_eq_add_neg, sub_self] at hValue
    rw [← hValue]
    exact hPoint j l.1 m.1 (l.2 - m.2)
  have hAnalytic j := T.runningSourceInput_analyticAt_of_series j r (hDisc.2.2.2.2 j).1
  have hInit := p8YColorInductionInvariantAt_zero_of_P188_and_runningWordMass
    T hT hCorr hσ C.κ_pos.le hρ (hActions 0).2.2 (hAnalytic 0) (hShellAnalytic 0)
    (fun hm e => ((hDisc.2.2.2.2 0).2 hm.ne' e).1)
  have hSlot := p8YSlotReplacementAt_of_colorInvariant T 0 (H 0) (hs 0) hρ hInit
    (hFin 0).1 (hFin 0).2
  have hGram : 20 * Real.sqrt C.cΓ ≤ C.ρ := by
    have h := C.gram_reserve
    change 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 0.09 at h
    rw [← mul_div_assoc] at h
    linarith only [(div_le_iff₀ hρ).mp h, hρ]
  apply p8YPhysical_item5Read_of_runningDisc_and_colorSuccessors T hT
    hDisc C.κ_pos hρ hCp.le (fun j => (H j).1.2.some) hPoint' hGram hCap
    (fun j => ⟨(hFin j).2, hV j⟩) hInit hSlot
  intro j
  have hDiv := T.nativeState_degreeReserves_of_smallRatio hT C (le_refl C.cΓ) j (hRatio (j+1))
  rw [T.nativeState_divisor_eq_prescription hT j] at hDiv
  obtain ⟨hζ, _, _, hBoost⟩ := hDiv
  rw [nativeReceivingUnit_eq_sqrt _ hζ] at hBoost
  have hτ : 0 ≤ Real.sqrt C.cΓ / C.ρ := by positivity
  have hBranch : Real.sqrt (‖(A j)⁻¹‖ / 2) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    change (5 / 4 : ℝ) * Real.sqrt (‖(A j)⁻¹‖ / 2) + _ ≤ _ at hBoost
    linarith only [hBoost]
  have hSelf : Real.sqrt (‖(A j)⁻¹‖ / 2) + Real.sqrt C.cΓ / C.ρ ≤ 4 / 5 := by
    linarith only [hBoost, hτ]
  refine hSuccessor hT j C.κ_pos hκCap hρ hCp hDisc (H j) (H (j+1)) (hs j) (hs (j+1))
    (fun k _ => hFin k) ((hP j).trans (by norm_num)) ((hV j).trans (by norm_num))
    hζ hBranch hSelf (hActions (j+1)).2.2 (hShellAnalytic (j+1)) hPack (hWick j) ?_ (hPoint' j)
  have hDecay : s j * ((7/6 : ℝ)^j * B) ≤ T.native.shell.dStar.val * B := by
    unfold s infraredScale
    rw [← mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hB.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      T.native.shell.dStar.property.le
  have hTerm : (Cp / C.cΓ) * (s j * ((7/6 : ℝ)^j * B)) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hDecay (div_nonneg hCp.le C.cΓ_pos.le)).trans (by linarith only [hCap])
  have hFactor : (C.c₁ / C.cΓ) / 2 *
      (((V j).normAt C.κ C.ρ (s j)).toReal + (Cp / C.c₁) * s j * ((7/6 : ℝ)^j * B)) =
      ((C.c₁ / C.cΓ) * ((V j).normAt C.κ C.ρ (s j)).toReal +
        (Cp / C.cΓ) * (s j * ((7/6 : ℝ)^j * B))) / 2 := by
    field_simp [C.c₁_pos.ne', C.cΓ_pos.ne']
  rw [hFactor]
  linarith only [hV j, hTerm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
