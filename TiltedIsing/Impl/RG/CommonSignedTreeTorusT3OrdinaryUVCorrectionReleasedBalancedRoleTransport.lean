-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedOwnerSwapRoles
import Mathlib.GroupTheory.Perm.Fin

/-! # Transport actual ordered slots of a balanced role mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Equiv

/-- Canonical balanced enumeration in common counted coordinates. -/
@[expose] noncomputable def uvCountedBalancedRoleEnum {N q n : ℕ} (r : Fin N → FirstTreeFieldRole)
    (hB : firstTreeRoleCount r .fastBlack = q) (hW : firstTreeRoleCount r .fastWhite = q)
    (hE : firstTreeRoleCount r .external = n) : Fin (q + q + n) ≃ Fin N :=
  (finCongr (by omega)).trans (firstTreeBalancedRoleEnum r (hW.trans hB.symm))

private theorem countedRoleEnum_readback {N q n : ℕ} (r : Fin N → FirstTreeFieldRole)
    (hB : firstTreeRoleCount r .fastBlack = q) (hW : firstTreeRoleCount r .fastWhite = q)
    (hE : firstTreeRoleCount r .external = n) :
    let read := uvCountedBalancedRoleEnum r hB hW hE
    (∀ i : Fin q, read (Fin.castAdd n (Fin.castAdd q i)) = (firstTreeRoleFibreEnum r .fastBlack hB i).val) ∧
    (∀ i : Fin q, read (Fin.castAdd n (Fin.natAdd q i)) = (firstTreeRoleFibreEnum r .fastWhite hW i).val) ∧
    (∀ i : Fin n, read (Fin.natAdd (q+q) i) = (firstTreeRoleFibreEnum r .external hE i).val) := by
  subst q n
  simp only [uvCountedBalancedRoleEnum, Equiv.trans_apply, finCongr_apply, Fin.cast_eq_self]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [firstTreeBalancedRoleEnum, Equiv.trans_apply, Equiv.sumCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Equiv.refl_apply, Sum.map_inl, Sum.map_inr, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv] <;> rfl

/-- The native transport of a balanced mask acts blockwise on the
canonical black, white and external enumeration. The statement is on
original occurrences, so coincident physical labels cannot change
the permutation that appears in the Wick sign. -/
theorem uvBalancedRoleEnum_transport
    {N M q n : ℕ} (r : Fin N → FirstTreeFieldRole) (s : Fin M → FirstTreeFieldRole)
    (e : Fin N ≃ Fin M) (he : ∀ i, s (e i) = r i)
    (hrB : firstTreeRoleCount r .fastBlack = q) (hrW : firstTreeRoleCount r .fastWhite = q)
    (hrE : firstTreeRoleCount r .external = n)
    (hsB : firstTreeRoleCount s .fastBlack = q) (hsW : firstTreeRoleCount s .fastWhite = q)
    (hsE : firstTreeRoleCount s .external = n) :
    let black := uvRoleFibreTransport r s e he .fastBlack hrB hsB
    let white := uvRoleFibreTransport r s e he .fastWhite hrW hsW
    let external := uvRoleFibreTransport r s e he .external hrE hsE
    let o := finSumFinEquiv.permCongr ((finSumFinEquiv.permCongr (black.sumCongr white)).sumCongr external)
    let r₀ := uvCountedBalancedRoleEnum r hrB hrW hrE
    let s₀ := uvCountedBalancedRoleEnum s hsB hsW hsE
    o.trans s₀ = r₀.trans e := by
  intro black white external o r₀ s₀
  obtain ⟨hr₁, hr₂, hr₃⟩ := countedRoleEnum_readback r hrB hrW hrE
  obtain ⟨hs₁, hs₂, hs₃⟩ := countedRoleEnum_readback s hsB hsW hsE
  apply Equiv.ext
  intro i
  cases i using Fin.addCases with
  | left j =>
    cases j using Fin.addCases with
    | left b =>
      simpa only [black, o, r₀, s₀, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.sumCongr_apply,
        finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left, hr₁, hs₁] using
        uvRoleFibreTransport_slot r s e he .fastBlack hrB hsB b
    | right w =>
      simpa only [white, o, r₀, s₀, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.sumCongr_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hr₂, hs₂] using
        uvRoleFibreTransport_slot r s e he .fastWhite hrW hsW w
  | right x =>
    simpa only [external, o, r₀, s₀, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.sumCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right, hr₃, hs₃] using
      uvRoleFibreTransport_slot r s e he .external hrE hsE x

end TiltedIsing.Impl.RG.Packet3
