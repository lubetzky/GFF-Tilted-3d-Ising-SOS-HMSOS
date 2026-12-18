-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainCut
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOrder
import Mathlib.Tactic

/-! # Recovering the original child owners of the two-link chain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The owner of a label in the reference children. Labels zero and two
are paired on the first edge, and labels one and three on the second. -/
@[expose] def whiteTwoCompensatorReferenceOwner (i : Fin 8) : Fin 3 :=
  ![1,2,0,1,0,2,0,0] i

/-- The ordered layout acts on original labels before site evaluation. -/
@[expose] def whiteTwoCompensatorOrderedSlots (k : WhiteTwoCompensatorOrder) :
    (Σ i : Fin 3, Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) ≃ Fin 8 :=
  (whiteTwoCompensatorFlatten k.1 k.2.1).trans (whiteTwoCompensatorOrder k)

private theorem whiteTwoCompensatorReferenceOwner_base (j : Fin 8) :
    whiteTwoCompensatorReferenceOwner (whiteTwoCompensatorBase j) = whiteTwoCompensatorBlock j := by
  fin_cases j <;> decide

private theorem whiteTwoCompensatorFlatten_reference_block :
    ∀ (i : Fin 3) (j : Fin (whiteTwoCompensatorDegree 0 false i + 2)),
      whiteTwoCompensatorBlock (whiteTwoCompensatorFlatten 0 false ⟨i,j⟩) = i := by
  decide

private theorem whiteTwoCompensatorOrderedSlots_owner_forward
    (k : WhiteTwoCompensatorOrder) (i : Fin 3)
    (s : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :
    whiteTwoCompensatorReferenceOwner (whiteTwoCompensatorOrderedSlots k ⟨i,s⟩) =
      whiteTwoCompensatorChildRole k.1 k.2.1 i := by
  rcases k with ⟨j, flip, σ, τ, υ⟩
  simp only [whiteTwoCompensatorOrderedSlots, Equiv.trans_apply, whiteTwoCompensatorOrder,
    Equiv.Perm.mul_apply, whiteTwoCompensatorReferenceOwner_base, whiteTwoCompensatorSlotPerm_block]
  have hm := whiteTwoCompensatorFlatten_move j flip i s
  exact (congrArg whiteTwoCompensatorBlock hm).trans
    (whiteTwoCompensatorFlatten_reference_block _ _)

/-- Relabelling the complete words changes the placed child index
through the prescribed child order. Each original label still belongs
to the reference owner at its end of the same chain edge. -/
theorem physicalT3_whiteTwoCompensatorOrderedSlots_owner
    (k : WhiteTwoCompensatorOrder) (j : Fin 8) :
    ((whiteTwoCompensatorOrderedSlots k).symm j).1 =
      (whiteTwoCompensatorChildRole k.1 k.2.1).symm (whiteTwoCompensatorReferenceOwner j) := by
  let order := whiteTwoCompensatorOrderedSlots k
  let role := whiteTwoCompensatorChildRole k.1 k.2.1
  let v := order.symm j
  have H : whiteTwoCompensatorReferenceOwner (order v) = role v.1 :=
    whiteTwoCompensatorOrderedSlots_owner_forward k v.1 v.2
  have hj := congrArg whiteTwoCompensatorReferenceOwner (order.apply_symm_apply j)
  exact (role.symm_apply_eq.mpr (hj.symm.trans H)).symm

end TiltedIsing.Impl.RG.Packet3
