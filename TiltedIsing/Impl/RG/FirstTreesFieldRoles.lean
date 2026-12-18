-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
import Mathlib.Tactic

/-! # Canonical balanced fast-black/fast-white/external slot carrier

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A role is attached to each original
occurrence. Enumerating its three fibres gives the exact carrier used
by the physical-source cumulant formula. The construction
requires equality of the two actual fast-colour counts, not a new
hypothesis about any estimate.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The three possible roles of an original field occurrence after
expanding it as fast plus external. -/
inductive FirstTreeFieldRole
  | fastBlack
  | fastWhite
  | external
  deriving DecidableEq

instance : Fintype FirstTreeFieldRole where
  elems := {.fastBlack,.fastWhite,.external}
  complete r := by cases r <;> simp

/-- Number of original slots with a prescribed role. -/
@[expose] noncomputable def firstTreeRoleCount {N : ℕ}
    (role : Fin N → FirstTreeFieldRole) (r : FirstTreeFieldRole) : ℕ :=
  Fintype.card {i : Fin N // role i = r}

/-- Splitting the role fibres as three disjoint summands is an exact
equivalence, independently of their cardinalities. -/
@[expose] def firstTreeRoleSumEquiv {N : ℕ} (role : Fin N → FirstTreeFieldRole) :
    (Σ r : FirstTreeFieldRole, {i : Fin N // role i = r}) ≃
      (({i : Fin N // role i = .fastBlack} ⊕ {i : Fin N // role i = .fastWhite}) ⊕
        {i : Fin N // role i = .external}) where
  toFun x := match x with
    | ⟨.fastBlack,i⟩ => .inl (.inl i)
    | ⟨.fastWhite,i⟩ => .inl (.inr i)
    | ⟨.external,i⟩ => .inr i
  invFun x := match x with
    | .inl (.inl i) => ⟨.fastBlack,i⟩
    | .inl (.inr i) => ⟨.fastWhite,i⟩
    | .inr i => ⟨.external,i⟩
  left_inv x := by obtain ⟨r,i⟩ := x; cases r <;> rfl
  right_inv x := by rcases x with (i | i) | i <;> rfl

/-- Enumeration of one actual finite role fibre. -/
@[expose] noncomputable def firstTreeRoleFibreEnum {N n : ℕ}
    (role : Fin N → FirstTreeFieldRole) (r : FirstTreeFieldRole)
    (h : firstTreeRoleCount role r = n) : Fin n ≃ {i : Fin N // role i = r} :=
  (Fintype.equivFinOfCardEq h).symm

/-- Canonical three-block enumeration of a balanced role assignment.
Every original occurrence is enumerated once, including external slots. -/
@[expose] noncomputable def firstTreeBalancedRoleEnum {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) :
    Fin (firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .fastBlack +
      firstTreeRoleCount role .external) ≃ Fin N :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((((firstTreeRoleFibreEnum role .fastBlack rfl).sumCongr
        (firstTreeRoleFibreEnum role .fastWhite h)).sumCongr
          (firstTreeRoleFibreEnum role .external rfl)).trans
            ((firstTreeRoleSumEquiv role).symm.trans (Equiv.sigmaFiberEquiv role))))

/-- The black block of the canonical enumeration consists of exactly
fast black occurrences. -/
theorem firstTreeBalancedRoleEnum_black {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (i : Fin (firstTreeRoleCount role .fastBlack)) :
    role (firstTreeBalancedRoleEnum role h
      (Fin.castAdd (firstTreeRoleCount role .external)
        (Fin.castAdd (firstTreeRoleCount role .fastBlack) i))) = .fastBlack := by
  simpa [firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv] using
    (firstTreeRoleFibreEnum role .fastBlack rfl i).property

/-- The white block consists of exactly fast white occurrences. -/
theorem firstTreeBalancedRoleEnum_white {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (i : Fin (firstTreeRoleCount role .fastBlack)) :
    role (firstTreeBalancedRoleEnum role h
      (Fin.castAdd (firstTreeRoleCount role .external)
        (Fin.natAdd (firstTreeRoleCount role .fastBlack) i))) = .fastWhite := by
  simp only [firstTreeBalancedRoleEnum, Equiv.trans_apply, Equiv.sumCongr_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.map_inl, Sum.map_inr]
  change role (firstTreeRoleFibreEnum role .fastWhite h i).val = .fastWhite
  exact (firstTreeRoleFibreEnum role .fastWhite h i).property

/-- The final block consists of exactly external occurrences. -/
theorem firstTreeBalancedRoleEnum_external {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (i : Fin (firstTreeRoleCount role .external)) :
    role (firstTreeBalancedRoleEnum role h
      (Fin.natAdd (firstTreeRoleCount role .fastBlack+firstTreeRoleCount role .fastBlack) i)) = .external := by
  simpa [firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv] using
    (firstTreeRoleFibreEnum role .external rfl i).property

end TiltedIsing.Impl.RG
