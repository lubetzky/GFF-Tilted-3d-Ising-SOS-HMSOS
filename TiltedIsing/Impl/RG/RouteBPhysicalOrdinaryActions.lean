-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedOrdinaryFiniteness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedZeroInput

/-! # Ordinary input agreement for the physical Route B run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

/-- The two ordinary caps and matched shell controls give the action
agreement used in the base and successor of the colour induction. -/
theorem p8YPhysical_ordinaryActions_of_causalCaps
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (C : JetFlowConstants) {B M K cPlanar Cp u : ℝ}
    (hCaps : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hu : 0 ≤ u) (hCold : M * d ≤ u) (hSmall : C.c₁ / C.cΓ * u ≤ 1) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let Y := (packet8NativeRunYPhysical T).toPrimitive
    let P j := D.input (Y.state j).1 (Y.state j).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let s := infraredScale T.native.shell
    ∀ j, (P j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal u ∧
      (V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal u ∧
      (sourceRGActionSetoid T.native j).r (P j) (V j) := by
  intro D Y P V s j
  obtain ⟨_, _, hRatio, hShell, _, _, hBound⟩ := hCaps
  let A := movingNativeChart T.outer
  let I := PhysicalT2BulkHistory.input A T.compensated
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hI (k : ℕ) : (I k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal u :=
    (hBound k).1.trans (ENNReal.ofReal_le_ofReal hCold)
  have hV (k : ℕ) : (V k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal u :=
    (hBound k).2.trans (ENNReal.ofReal_le_ofReal hCold)
  have hInit : I 0 = T.compensated := physicalT2_firstInput A T.compensated _
  have hSeed : T.compensated.FiniteAt C.κ C.ρ (s 0) :=
    hInit ▸ (hI 0).trans_lt ENNReal.ofReal_lt_top
  have hF := T.nativeOrdinaryFiniteness_of_stoppedInputBounds hT C j hSeed
    (fun k _ => ⟨(hShell k).2.2, hRatio (k+1)⟩)
    (fun k _ => ⟨u, hu, hSmall, hI k, hV k⟩) j le_rfl
  have hState : P j = I j := by
    unfold P I PhysicalT2BulkHistory.input
    rw [(p8YPhysical_state_of_isMatched T hT j).1]
  rw [hState]
  refine ⟨hI j, hV j, ?_⟩
  cases j with
  | zero =>
      exact T.nativeState_input_action_eq_prescription_zero_of_finiteAt hT
        C.κ_pos hρ hSeed hF.2.2.2
  | succ j =>
      exact T.nativeState_input_action_eq_prescription_succ_of_finiteAt hT j
        C.κ_pos hρ hF.1 hF.2.1 hF.2.2.1 hF.2.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
