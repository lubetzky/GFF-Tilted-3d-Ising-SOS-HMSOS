-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYDiscVacuumRead
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore

/-! # Signed all-order rows of the physical Route B run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height
open scoped NNReal

/-- The physical run reads the native scalar Taylor coefficient at every
positive source order. The running disc controls the vacuum rows of each
allocation, and the colour successors identify their signed sums with the
primitive recursion before any spatial test or two-source specialization. -/
theorem packet9RouteBPhysical_connectedOutput_eq_of_runningDisc
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ R B Ci Cg Cp : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (hDisc : P8RunningDisc T κ ρ R B r) (hκ : 0 < κ) (hρ : 0 < ρ) (hCp : 0 ≤ Cp)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Ci Cg)
    (hPoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDegree : 20 * Real.sqrt Cg ≤ ρ)
    (hCap : 2 * (Cp / Cg) * (T.native.shell.dStar.val * B) ≤ 1 / 4)
    (hOrdinary : ∀ j, let s := infraredScale T.native.shell j
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      U.FiniteAt κ ρ s ∧ (Ci / Cg) * (U.normAt κ ρ s).toReal ≤ 1 / 4)
    (hZero : P8YColorInductionInvariantAt T 0 κ ρ)
    (hZeroSlot : P8YSlotReplacementAt (T := T) 0)
    (hStep : ∀ j, P8YColorInductionSuccessorAt T j κ ρ) :
    ∀ j {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge),
      (packet8NativeRunYPhysical T).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 =
        T.signedScalarReadout j e := by
  have hAll (j : ℕ) : P8YColorInductionInvariantAt T j κ ρ ∧ P8YSlotReplacementAt (T := T) j := by
    induction j with
    | zero => exact ⟨hZero, hZeroSlot⟩
    | succ j ih => exact hStep j ih.1
  have hNative := p8NativeRows_of_runningDisc T hDisc hκ hρ hCp G hPoint hDegree hCap hOrdinary
  intro j m e
  have hMass : P8YAllocationRowsSummableAt (T := T) j := p8YAllocationRowsSummableAt_of_runningDisc T j hDisc hρ (G j) (hPoint j) (hOrdinary j).1
  exact p8Connected_eq_of_arity T (packet8NativeRunYPhysical T) j e ((hNative j).2.2 e)
    (p8YArityAt_of_prefix_and_slots T hT j (hAll j).1.1 hMass (hAll j).2
      (fun e => (hNative j).2.2 e) e)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
