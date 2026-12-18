-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocatedChild

/-! # The all-depth allocated-child induction interface for physical Y -/

@[expose] public section

open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-! The ordinary child is compared in the source-free action class. Every
positive-source child is compared with its native Taylor readout, retaining
its mask and ordered source labels. -/

/-- Child comparison at one depth, with the empty allocation in the
source-free action class and every positive allocation in its native signed
readout. -/
def P8YAllocatedChildTableAt (j : ℕ) : Prop :=
  let P := (packet8NativeRunYPhysical T).toPrimitive
  (sourceRGActionSetoid T.native j).r (P.ordinaryPrefix j)
    (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) ∧
  ∀ {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (mask : (Fin n → JetLeg) → Prop) [Decidable (mask α)],
    (if mask α then P.sourcePrepared j (List.ofFn e) n α z else 0) =
      T.runningVacuumChild j mask α z e

/-- The all-order allocated-child table has the endpoint base. The
empty allocation uses the matched physical prefix; positive allocations use
the corrected endpoint readout, with no loss of masks or repeated labels. -/
theorem p8YPhysical_allocatedChildTable_zero_of_P188
    (hT : T.IsMatched) {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    (hprefix : P8YPrefix T 0) :
    P8YAllocatedChildTableAt T 0 := by
  classical
  change
    (sourceRGActionSetoid T.native 0).r
      ((packet8NativeRunYPhysical T).toPrimitive.ordinaryPrefix 0)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0) ∧ _
  refine ⟨p8YPhysical_initial_emptyChild_symbol_eq_native_of_prefix T hprefix, ?_⟩
  intro m hm e n hn α z mask hmask
  exact packet8YPhysical_initial_markedChild_eq_runningVacuumChild_of_P188
    T hT hP188 hr hm e hn α z mask

/-- Once the physical successor comparison is established at each depth,
the allocated-child table propagates by induction without changing its
source-free or positive-order clauses. -/
theorem p8YPhysical_allocatedChildTable_allDepth_of_successor
    (hzero : P8YAllocatedChildTableAt T 0)
    (hsucc : ∀ j, P8YAllocatedChildTableAt T j → P8YAllocatedChildTableAt T (j + 1)) :
    ∀ j, P8YAllocatedChildTableAt T j := by
  intro j
  induction j with
  | zero => exact hzero
  | succ j ih => exact hsucc j ih

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
