-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorReadout
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumRowMass
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningMajorant
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumSeries
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation
import Mathlib.Tactic

/-! # The physical lattice Item 5 read on the packed native disc -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Height
open scoped ENNReal NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The packed word bound controls the vacuum sum at every fixed source
allocation of the physical expansion. -/
theorem p8YAllocationRowsSummableAt_of_runningDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {κ ρ R B Ci Cg Cp : ℝ} {r : Finset CoefficientRgEdge → NNReal}
    (h : P8RunningDisc T κ ρ R B r) (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Ci Cg)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j)) :
    P8YAllocationRowsSummableAt (T := T) j := by
  obtain ⟨hR, _, ⟨σ, _, hσ, hMarked⟩, _, hAll⟩ := h
  obtain ⟨hSeries, hWord⟩ := hAll j
  let bound (m : ℕ) := (7 / 6 : ℝ)^j * B / R^m
  have hBounds {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) ≤ bound m := by
    obtain ⟨hSum, hLe⟩ := hWord hm e
    exact ⟨hSum, (le_div_iff₀ (pow_pos hR m)).mpr hLe⟩
  have hFix := (T.runningVacuum_degreeCap_of_wordBound j κ hρ
    (fun m _ => bound m) hBounds).1
  exact p8YAllocationRowsSummableAt_of_nativeFixedMarkBudget T j σ hσ
    (hMarked.trans_lt ENNReal.ofReal_lt_top) hρ hU G hpoint
    (T.runningSourceInput_analyticAt_of_series j r hSeries) _ hFix

/-- The packed disc supplies both the fixed-allocation mass and the scalar
Taylor series used by the physical lattice readout. -/
theorem p8YPhysical_item5Read_of_runningDisc_and_colorSuccessors
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ R B Ci Cg Cp : ℝ} {r : Finset CoefficientRgEdge → NNReal}
    (h : P8RunningDisc T κ ρ R B r)
    (hk : 0 < κ) (hρ : 0 < ρ) (hp : 0 ≤ Cp)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Ci Cg)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDeg : 20 * Real.sqrt Cg ≤ ρ)
    (hCap : 2 * (Cp / Cg) * (T.native.shell.dStar.val * B) ≤ 1 / 4)
    (hU : ∀ j, let s := infraredScale T.native.shell j
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      U.FiniteAt κ ρ s ∧ (Ci / Cg) * (U.normAt κ ρ s).toReal ≤ 1 / 4)
    (hZero : P8YColorInductionInvariantAt T 0 κ ρ)
    (hZeroSlot : P8YSlotReplacementAt (T := T) 0)
    (hStep : ∀ j, P8YColorInductionSuccessorAt T j κ ρ) :
    ∀ j i t p u, HasSum (fun z : ℤ × ℤ =>
      heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read 1 (packet8NativeRunYPhysical T) j i t p u := by
  have hNative := p8NativeRows_of_runningDisc T h hk hρ hp G hpoint hDeg hCap hU
  apply p8YPhysical_item5Read_of_colorSuccessors T hT hZero hZeroSlot hStep
  · exact fun j => p8YAllocationRowsSummableAt_of_runningDisc T j h hρ (G j) (hpoint j) (hU j).1
  · exact fun j _ e => (hNative j).2.2 e
  · intro j i t z
    let e : Fin 2 → CoefficientRgEdge := ![(0,i),(-z,t)]
    let shift : ℤ × ℤ := (z.1, -z.2)
    have hEdges : (fun k => ((e k).1 + selectedPatchFourierCoord shift, (e k).2)) =
        ![(z,i),(0,t)] := by
      funext k
      fin_cases k <;> simp [e, shift, selectedPatchFourierCoord]
    have hShift := packet8NativeShellPair_translate_intrinsic T
      (fun E k => (hNative k).2.1 E) j e shift
    rw [hEdges] at hShift
    exact hShift.symm

end TiltedIsing.Impl.RG
