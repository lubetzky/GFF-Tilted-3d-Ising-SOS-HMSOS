-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
import Mathlib.Tactic

/-! # Prescribed, generated, and measured kernel histories

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

def KernelChart.next {j : ℕ} (h : Hist (j+1)) (B : JetKernel D.p) :=
  (D.oldLocal h).add (D.rem (j+1) B)
abbrev KernelState (D : KernelChart) (j : ℕ) := Hist j × JetKernel D.p
def KernelChart.advance {j : ℕ} (u : KernelState D j) (v : JetFlowLocalVector) : KernelState D (j+1) :=
  let B := D.step u.1 u.2
  let h := Fin.snoc u.1 (v,(D.read u.1 B).2.1)
  (h,D.next h B)
def KernelChart.generated (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector) :
    (j : ℕ) → KernelState D j
  | 0 => (fun _ => (v 0,0), V)
  | j+1 => D.advance (generated V v j) (v (j+1))
def KernelChart.prescribed (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) : ℕ → JetKernel D.p
  | 0 => V
  | j+1 => D.next (j:=j) (fun i => h i.val) (D.step (j:=j) (fun i => h i.val) (prescribed V h j))
def KernelChart.measuredLocals {j : ℕ} (h : Hist j) (B : JetKernel D.p) : JetFlowLocalVector :=
  let r := D.read h B
  (r.1.nu,fun w a => r.1.slope w a - r.2.1 * D.unitJet w a,
    r.1.quartic / (1+r.2.1)^2)
def KernelChart.measured (V : JetKernel D.p) (v₀ : JetFlowLocalVector) : (j : ℕ) → KernelState D j
  | 0 => (fun _ => (v₀,0),V)
  | j+1 =>
    let u := measured V v₀ j
    D.advance u (D.measuredLocals u.1 (D.step u.1 u.2))
theorem KernelChart.twoShell {V : JetKernel D.p} (v : ℕ → JetFlowLocalVector) :
    let first := D.advance ((fun _ : Fin 1 => (v 0,0)),V) (v 1)
    let B := D.step first.1 first.2
    (D.generated V v 2).2 = D.next (Fin.snoc first.1 (v 2,(D.read first.1 B).2.1)) B := rfl

end
end TiltedIsing.Impl.RG.Packet3
