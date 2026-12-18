-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # Transport of the two retained colour blocks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuumPlanar_roleSlot_black {n : ℕ} {role : Fin n → FirstTreeFieldRole}
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (j : Fin (firstTreeRoleCount role .fastBlack)) :
    (firstTreeRoleFibreEnum role .fastBlack rfl j).val = firstTreeRoleBlackSlot role h j := by
  simp [firstTreeRoleBlackSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv]

private theorem vacuumPlanar_roleSlot_white {n : ℕ} {role : Fin n → FirstTreeFieldRole}
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (j : Fin (firstTreeRoleCount role .fastBlack)) :
    (firstTreeRoleFibreEnum role .fastWhite h j).val = firstTreeRoleWhiteSlot role h j := by
  simp only [firstTreeRoleWhiteSlot, firstTreeBalancedRoleEnum, Equiv.trans_apply,
    Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.map_inl, Sum.map_inr]
  rfl

/-- An equivalence of original occurrences preserving the retained
role gives the two order-preserving readout identities for the black
and white blocks. Each block has its own permutation. -/
theorem vacuumPlanar_roleSlots_equiv_of_role
    {n m : ℕ} {r : Fin n → FirstTreeFieldRole} {s : Fin m → FirstTreeFieldRole}
    (e : Fin n ≃ Fin m) (he : ∀ j, s (e j) = r j)
    (hr : firstTreeRoleCount r .fastWhite = firstTreeRoleCount r .fastBlack)
    (hs : firstTreeRoleCount s .fastWhite = firstTreeRoleCount s .fastBlack) :
    let P := Fin (firstTreeRoleCount r .fastBlack)
    let Q := Fin (firstTreeRoleCount s .fastBlack)
    ∃ B W : P ≃ Q,
      (∀ j, e (firstTreeRoleBlackSlot r hr j) = firstTreeRoleBlackSlot s hs (B j)) ∧
      (∀ j, e (firstTreeRoleWhiteSlot r hr j) = firstTreeRoleWhiteSlot s hs (W j)) := by
  intro P Q
  let fibre (c : FirstTreeFieldRole) : {j // r j = c} ≃ {j // s j = c} :=
    { toFun := fun j => ⟨e j.val, (he j.val).trans j.property⟩
      invFun := fun j => ⟨e.symm j.val, (he (e.symm j.val)).symm.trans
        (by rw [e.apply_symm_apply]; exact j.property)⟩
      left_inv := fun j => Subtype.ext (e.symm_apply_apply j.val)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.val) }
  let Rb := firstTreeRoleFibreEnum r .fastBlack rfl
  let Sb := firstTreeRoleFibreEnum s .fastBlack rfl
  let Rw := firstTreeRoleFibreEnum r .fastWhite hr
  let Sw := firstTreeRoleFibreEnum s .fastWhite hs
  let B := Rb.trans ((fibre .fastBlack).trans Sb.symm)
  let W := Rw.trans ((fibre .fastWhite).trans Sw.symm)
  refine ⟨B,W,fun j => ?_,fun j => ?_⟩
  · rw [← vacuumPlanar_roleSlot_black hr, ← vacuumPlanar_roleSlot_black hs]
    exact (congrArg Subtype.val (Sb.apply_symm_apply (fibre .fastBlack (Rb j)))).symm
  · rw [← vacuumPlanar_roleSlot_white hr, ← vacuumPlanar_roleSlot_white hs]
    exact (congrArg Subtype.val (Sw.apply_symm_apply (fibre .fastWhite (Rw j)))).symm

end TiltedIsing.Impl.RG.Packet3

