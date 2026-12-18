-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYInitialAllOrderTable
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumAllocations
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget

/-! # Positive-order allocated children at the initial endpoint -/

@[expose] public section

open TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-! Positive child rows use the source-dependent Taylor readout. -/

/-- The shell-zero physical Y child of any positive source order is exactly
the native Taylor child used by the vacuum allocation formula. The mask is
kept on both sides, so an allocated child is not discarded when its datum
places the child outside the active source support. -/
theorem packet8YPhysical_initial_markedChild_eq_runningVacuumChild_of_P188
    (hT : T.IsMatched) {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {m n : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    (hn : 0 < n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (mask : (Fin n → JetLeg) → Prop) [Decidable (mask α)] :
    (if mask α then
      (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 0 (List.ofFn e) n α z
      else 0) = T.runningVacuumChild 0 mask α z e := by
  classical
  by_cases hmask : mask α
  · rw [ite_eq_left hmask]
    have hseed := packet8NativeRunYPhysical_initial_readout_eq_native_of_P188
      T hT hP188 hr hm e hn α z
    rw [hseed, T.signedLatticeReadout_eq_fieldDifference 0 n α z hm e]
    simp [Packet8NativeTrajectoryAt.runningVacuumChild, hmask, hm.ne']
  · rw [ite_eq_right hmask]
    simp [Packet8NativeTrajectoryAt.runningVacuumChild, hmask]

/-- The empty allocation is compared in the source-free Fourier convention:
the physical Y ordinary child and the native sampled input represent the
same action on the conserving physical momentum carrier. -/
theorem p8YPhysical_initial_emptyChild_symbol_eq_native_of_prefix
    (hprefix : P8YPrefix T 0) :
    (sourceRGActionSetoid T.native 0).r
      ((packet8NativeRunYPhysical T).toPrimitive.ordinaryPrefix 0)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0) := by
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let P := (packet8NativeRunYPhysical T).toPrimitive
  have hzero : KernelChart.z (fun i : Fin 1 => P.history i.val) = 0 := by
    have hratio := packet8NativeRunYPhysical_initialRatio (T := T)
    have hratio' : (P.history (Fin.last 0).val).2 = 0 := by
      simpa [P, Item5PrescribedExpansion.toPrimitive] using hratio
    simpa only [KernelChart.z] using hratio'
  have hinput : D.input (P.state 0).1 (P.state 0).2 = P.ordinary := by
    change D.input (fun i : Fin 1 => P.history i.val) P.ordinary = P.ordinary
    exact D.first_input_eq_endpoint _ hzero P.ordinary
  have hread := hprefix.1
  change (sourceRGActionSetoid T.native 0).r
    (D.input (P.state 0).1 (P.state 0).2)
    (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0) at hread
  rw [hinput] at hread
  simpa only [Item5PrimitivePrefix.ordinaryPrefix] using hread

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
