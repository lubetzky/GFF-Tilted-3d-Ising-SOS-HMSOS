-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOwners
import Mathlib.Tactic

/-! # Original slots in each placed child of the two-link chain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem orderedSlot_reference (k : WhiteTwoCompensatorOrder)
    (i : Fin 3) (s : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :
    whiteTwoCompensatorOrderedSlots k ⟨i,s⟩ =
      whiteTwoCompensatorBase
        (whiteTwoCompensatorSlotPerm k.2.2.1 k.2.2.2.1 k.2.2.2.2
          (whiteTwoCompensatorFlatten 0 false
            ⟨whiteTwoCompensatorChildRole k.1 k.2.1 i, Fin.cast (by rfl) s⟩)) := by
  simp only [whiteTwoCompensatorOrderedSlots, Equiv.trans_apply, whiteTwoCompensatorOrder,
    Equiv.Perm.mul_apply]
  rw [whiteTwoCompensatorFlatten_move]

private theorem flatten_reference_quartic (s : Fin 4) :
    whiteTwoCompensatorFlatten 0 false ⟨0, Fin.cast (by rfl) s⟩ = Fin.castAdd 4 s := by
  fin_cases s <;> decide

private theorem flatten_reference_first (s : Fin 2) :
    whiteTwoCompensatorFlatten 0 false ⟨1, Fin.cast (by rfl) s⟩ =
      Fin.natAdd 4 (Fin.castAdd 2 s) := by
  fin_cases s <;> decide

private theorem flatten_reference_second (s : Fin 2) :
    whiteTwoCompensatorFlatten 0 false ⟨2, Fin.cast (by rfl) s⟩ =
      Fin.natAdd 4 (Fin.natAdd 2 s) := by
  fin_cases s <;> decide

/-- The quartic slots in a placed child are its original reference
slots in its chosen order. -/
theorem whiteTwoCompensatorOrderedSlots_quartic (k : WhiteTwoCompensatorOrder) (i : Fin 3)
    (hi : whiteTwoCompensatorChildRole k.1 k.2.1 i = 0)
    (s : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :
    whiteTwoCompensatorOrderedSlots k ⟨i,s⟩ =
      whiteTwoCompensatorBase (Fin.castAdd 4 (k.2.2.1
        (Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s))) := by
  rw [orderedSlot_reference]
  let t : Fin 4 := Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s
  have H : whiteTwoCompensatorFlatten 0 false
      ⟨whiteTwoCompensatorChildRole k.1 k.2.1 i, Fin.cast (by rfl) s⟩ =
      Fin.castAdd 4 t := by
    refine Eq.trans ?_ (flatten_reference_quartic _)
    apply congrArg (whiteTwoCompensatorFlatten 0 false)
    exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg
      (fun c => whiteTwoCompensatorDegree 0 false c + 2) hi)).2 rfl)
  rw [H]
  change whiteTwoCompensatorBase
    (whiteTwoCompensatorSlotPerm _ _ _ ((@finSumFinEquiv 4 4) (Sum.inl t))) = _
  simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- The first compensator retains its own order even after the children
have moved. -/
theorem whiteTwoCompensatorOrderedSlots_first (k : WhiteTwoCompensatorOrder) (i : Fin 3)
    (hi : whiteTwoCompensatorChildRole k.1 k.2.1 i = 1)
    (s : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :
    whiteTwoCompensatorOrderedSlots k ⟨i,s⟩ =
      whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.castAdd 2 (k.2.2.2.1
        (Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s)))) := by
  rw [orderedSlot_reference]
  let t : Fin 2 := Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s
  have H : whiteTwoCompensatorFlatten 0 false
      ⟨whiteTwoCompensatorChildRole k.1 k.2.1 i, Fin.cast (by rfl) s⟩ =
      Fin.natAdd 4 (Fin.castAdd 2 t) := by
    refine Eq.trans ?_ (flatten_reference_first _)
    apply congrArg (whiteTwoCompensatorFlatten 0 false)
    exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg
      (fun c => whiteTwoCompensatorDegree 0 false c + 2) hi)).2 rfl)
  rw [H]
  change whiteTwoCompensatorBase
    (whiteTwoCompensatorSlotPerm _ _ _ ((@finSumFinEquiv 4 4) (Sum.inr ((@finSumFinEquiv 2 2) (Sum.inl t))))) = _
  simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  rfl

/-- The second compensator has a different reference block from the
first one, including when both occupy the same site. -/
theorem whiteTwoCompensatorOrderedSlots_second (k : WhiteTwoCompensatorOrder) (i : Fin 3)
    (hi : whiteTwoCompensatorChildRole k.1 k.2.1 i = 2)
    (s : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :
    whiteTwoCompensatorOrderedSlots k ⟨i,s⟩ =
      whiteTwoCompensatorBase (Fin.natAdd 4 (Fin.natAdd 2 (k.2.2.2.2
        (Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s)))) := by
  rw [orderedSlot_reference]
  let t : Fin 2 := Fin.cast (by simp [whiteTwoCompensatorDegree, hi]) s
  have H : whiteTwoCompensatorFlatten 0 false
      ⟨whiteTwoCompensatorChildRole k.1 k.2.1 i, Fin.cast (by rfl) s⟩ =
      Fin.natAdd 4 (Fin.natAdd 2 t) := by
    refine Eq.trans ?_ (flatten_reference_second _)
    apply congrArg (whiteTwoCompensatorFlatten 0 false)
    exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg
      (fun c => whiteTwoCompensatorDegree 0 false c + 2) hi)).2 rfl)
  rw [H]
  change whiteTwoCompensatorBase
    (whiteTwoCompensatorSlotPerm _ _ _ ((@finSumFinEquiv 4 4) (Sum.inr ((@finSumFinEquiv 2 2) (Sum.inr t))))) = _
  simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inr]
  rfl

end TiltedIsing.Impl.RG.Packet3
