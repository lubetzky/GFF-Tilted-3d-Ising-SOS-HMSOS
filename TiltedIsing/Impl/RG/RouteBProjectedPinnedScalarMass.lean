-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.F54ReferenceRun
public import TiltedIsing.Impl.RG.RouteBReferenceScalarDisplacementMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.F54ReferenceRun
import all TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB

/-! # Absolute pinned scalar readout in the Item 5 normalization -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The joint BBF estimate bounds the absolute pinned kernel of the
selected expansion, with the same connected scalar and the factor (2v). -/
theorem packet8RouteB_item5Kernel_summable_of_BBFRows
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (j : ℕ) (i t : Fin 3) (v : ℂ)
    (hMass : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
        [(0,i),(-z.1,t)] z.2‖)) :
    Summable (fun z => ‖p180Item5Kernel v Y j i t z‖) := by
  let row (z : Pt × BulkVacuumRowIndex 2) :=
    (2 * v) * bulkVacuumBBFRow (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
      [(0,i),(-z.1,t)] z.2
  have hJoint : Summable (fun z => ‖row z‖) := by
    simpa only [row, norm_mul] using hMass.mul_left ‖2 * v‖
  apply ((summable_prod_of_nonneg (fun z => norm_nonneg (row z))).mp hJoint).2
    |>.of_nonneg_of_le (fun z => norm_nonneg _) ?_
  intro z
  have hRead := (bulkVacuumBBFRows_hasSum_of_summable (Y.toPrimitive.paired j)
    (Y.toPrimitive.sourcePrepared j) (e := [(0,i),(-z,t)]) (by simp)
    (hMass.prod_factor z)).mul_left (2 * v)
  have hVal : p180Item5Kernel v Y j i t z =
      (2 * v) * connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
        [(0,i),(-z,t)] := by
    simp only [p180Item5Kernel, p180Item5Pair, Item5PrescribedExpansion.connectedOutput,
      show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.ofFn_succ, List.ofFn_zero,
      sourceRGRawSector, dite_true, mul_assoc]
  rw [hVal]
  exact hRead.norm_le_of_bounded (hJoint.prod_factor z).hasSum (fun _ => le_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
