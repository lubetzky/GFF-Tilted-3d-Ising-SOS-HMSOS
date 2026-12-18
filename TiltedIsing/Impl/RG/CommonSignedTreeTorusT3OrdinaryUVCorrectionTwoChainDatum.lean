-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainTree
import Mathlib.Tactic

/-! # Canonical colour data for the three-child white-chain orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Map each placed child to its reference role along the path, starting
from the quartic and then reading the two compensators. -/
@[expose] def whiteTwoCompensatorChildRole (j : Fin 3) (flip : Bool) : Equiv.Perm (Fin 3) :=
  (if flip then Equiv.swap 1 2 else 1) * (finRotate 3) ^ j.val

/-- Only the reference primitive has four fields. -/
@[expose] def whiteTwoCompensatorDegree (j : Fin 3) (flip : Bool) (i : Fin 3) : ℕ :=
  if whiteTwoCompensatorChildRole j flip i = 0 then 2 else 0

/-- Concatenate the placed children in their native order. -/
@[expose] def whiteTwoCompensatorFlatten (j : Fin 3) (flip : Bool) :
    (Σ i : Fin 3, Fin (whiteTwoCompensatorDegree j flip i + 2)) ≃ Fin 8 :=
  finSigmaFinEquiv.trans (finCongr (by
    fin_cases j <;> cases flip <;>
      simp [Fin.sum_univ_three, whiteTwoCompensatorDegree, whiteTwoCompensatorChildRole] <;> decide))

/-- Moving children and then flattening their reference roles gives
the same labels as flattening first and moving their two- or four-slot
blocks. This includes a single fixed order for the two-site chain. -/
theorem whiteTwoCompensatorFlatten_move (j : Fin 3) (flip : Bool)
    (i : Fin 3) (s : Fin (whiteTwoCompensatorDegree j flip i + 2)) :
    whiteTwoCompensatorChildPerm j flip (whiteTwoCompensatorFlatten j flip ⟨i,s⟩) =
      whiteTwoCompensatorFlatten 0 false
        ⟨whiteTwoCompensatorChildRole j flip i, Fin.cast (by rfl) s⟩ := by
  revert i
  fin_cases j <;> cases flip <;> decide

/-- The physical colour selector for one ordered labelling of the
two-compensator chain. Labels are assigned before evaluation at sites. -/
@[expose] noncomputable def physicalT3WhiteTwoCompensatorDatum
    (k : WhiteTwoCompensatorOrder) (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0) :
    {d : JetKernelOneStepColorDatum 3 // d.pairs = 2 ∧ d.external = 4} :=
  physicalT3QuarticCorrectionDatum (by decide) (whiteTwoCompensatorDegree k.1 k.2.1)
    (fun i => by
      by_cases h : whiteTwoCompensatorChildRole k.1 k.2.1 i = 0
      · rw [whiteTwoCompensatorDegree, if_pos h]
        decide
      · rw [whiteTwoCompensatorDegree, if_neg h]
        decide)
    ((whiteTwoCompensatorFlatten k.1 k.2.1).trans (whiteTwoCompensatorOrder k))
    leg hB hW

end TiltedIsing.Impl.RG.Packet3
