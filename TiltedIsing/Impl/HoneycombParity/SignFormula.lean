-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Impl.HoneycombParity.ModelSign
public import TiltedIsing.Impl.HoneycombParity.ModelConjugacy

/-!
# The sign formula and the honeycomb-parity input (final assembly)

`signFormulaStatement` computes the sign of the black-to-white permutation of a torus matching
from the skew basis data `(n + 1, k, u)`, and `honeycombTorusParitySignInput_holds` is
`HoneycombTorusParitySignInput`.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- The sign formula for a torus matching. -/
theorem signFormulaStatement : SignFormulaStatement := by
  intro L _ _ hL Mt n k u hb
  set M := Mt.lift_of_injective hL with hM
  obtain ⟨-, hk, -, hkL, -, -⟩ := id hb
  have hnn := diagDrop_nonneg M k
  by_cases h0 : (diagDrop M k).toNat = 0
  · -- no moved coordinate: the permutation is the identity and `b = 0`
    have hz : diagDrop M k = 0 := by omega
    have hnm := not_isMoved_of_diagDrop_eq_zero M hk hkL hz
    have hid : torusMatchingPerm Mt = 1 := by
      ext q
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact (torusMatchingPerm_mk_eq_self_iff hL Mt p).mpr (hnm p)
    rw [hid, map_one, h0, matchingHeight_eq_zero_of_not_isMoved M hnm u]
    simp
  · have hr0 : 0 < (diagDrop M k).toNat := Nat.pos_of_ne_zero h0
    have hr : diagDrop M k = ((diagDrop M k).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
    have : NeZero (diagDrop M k).toNat := ⟨h0⟩
    obtain ⟨e, he⟩ := modelConjugacyStatement L hL Mt n k u hb _ hr hr0 _ rfl
    have h₁ : ∀ q : HexCoord ⧸ L, torusMatchingPerm Mt (torusMatchingPerm Mt q) ≠
        torusMatchingPerm Mt q ↔ torusMatchingPerm Mt q ≠ q :=
      fun q => (Equiv.apply_eq_iff_eq _).not
    rw [← Equiv.Perm.sign_subtypePerm (torusMatchingPerm Mt)
      (p := fun q => torusMatchingPerm Mt q ≠ q) h₁ (fun q hq => hq)]
    rw [Equiv.Perm.sign_eq_sign_of_equiv _ _ e (fun q => ?_)]
    · exact modelSignStatement n _ _
    · obtain ⟨q', hq', hq''⟩ := he q
      have : (Equiv.Perm.subtypePerm (torusMatchingPerm Mt) h₁ q) = q' := Subtype.ext hq'.symm
      rw [this]
      exact hq''

/-- The sign of the black-to-white permutation of a honeycomb torus matching depends
only on the parities of its height periods. -/
theorem honeycombTorusParitySignInput_holds : HoneycombTorusParitySignInput :=
  honeycombTorusParitySignInput_of_signFormula signFormulaStatement

end TiltedIsing.Impl.HoneycombParity

end
