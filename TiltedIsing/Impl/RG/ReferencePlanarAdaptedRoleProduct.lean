-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-! # Chiral factor bookkeeping for retained selections

The product over all occurrence weights splits exactly into the contracted
black rows and retained occurrences when white rows have unit weight. This
algebraic identity does not assume the factors are nonzero.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- Regroup occurrence factors according to the balanced role enumeration.
The white block is omitted when its weights are one. -/
theorem referencePlanar_roleProduct_black_external {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (a : Fin N → ℂ)
    (hw : ∀ i, a (firstTreeRoleWhiteSlot role h i) = 1) :
    (∏ i, a i) =
      (∏ i, a (firstTreeRoleBlackSlot role h i)) *
        ∏ i, a (firstTreeRoleExternalSlot role h i) := by
  calc
    _ = ∏ i, a (firstTreeBalancedRoleEnum role h i) :=
      (Fintype.prod_equiv (firstTreeBalancedRoleEnum role h) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fin.prod_univ_add, Fin.prod_univ_add]
      change ((∏ i, a (firstTreeRoleBlackSlot role h i)) *
        (∏ i, a (firstTreeRoleWhiteSlot role h i))) *
          (∏ i, a (firstTreeRoleExternalSlot role h i)) = _
      simp only [hw, Finset.prod_const_one, mul_one]

end TiltedIsing.Impl.RG
