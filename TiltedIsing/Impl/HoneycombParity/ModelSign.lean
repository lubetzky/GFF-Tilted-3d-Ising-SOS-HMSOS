-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Impl.HoneycombParity.Assembly

/-!
# The sign of the model permutation (honeycomb-parity input)

`modelPerm n r b` is a slice rotation on `Fin (n + 1)` for each of the `r` height labels, composed
with the shift `-b` of the height labels on the last slice. Its sign is
`(-1) ^ (r * n + (r + 1) * |b|)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

/-- The sign of the cyclic shift `x ↦ x + 1` of `ZMod (m + 1)`. -/
theorem sign_addRight_one (m : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (m + 1))) = (-1 : ℤˣ) ^ m := by
  have h := Equiv.Perm.sign_eq_sign_of_equiv (Equiv.addRight (1 : ZMod (m + 1))) (finRotate (m + 1))
    (show ZMod (m + 1) ≃ Fin (m + 1) from Equiv.refl _) (fun i => by
      rw [finRotate_apply]
      rfl)
  rw [h, sign_finRotate]
  simp

/-- The sign of an integer power of `(-1 : ℤˣ)` depends only on `|z|`. -/
theorem neg_one_zpow_eq_pow_natAbs (z : ℤ) : (-1 : ℤˣ) ^ z = (-1) ^ z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp only [zpow_natCast]
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast, Int.units_inv_eq_self]

/-- The sign of the shift by an integer `b` on `ZMod (m + 1)`. -/
theorem sign_addRight_intCast (m : ℕ) (b : ℤ) :
    Equiv.Perm.sign (Equiv.addRight (-(b : ZMod (m + 1)))) =
      (-1 : ℤˣ) ^ ((m + 1 + 1) * b.natAbs) := by
  have h : Equiv.addRight (-(b : ZMod (m + 1))) = Equiv.addRight (1 : ZMod (m + 1)) ^ (-b) := by
    rw [Equiv.zsmul_addRight]
    simp
  rw [h, map_zpow, sign_addRight_one, ← zpow_natCast, ← zpow_mul, neg_one_zpow_eq_pow_natAbs]
  have h2 : ((m : ℤ) * -b).natAbs = m * b.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  rw [h2, show (m + 1 + 1) * b.natAbs = m * b.natAbs + 2 * b.natAbs by ring, pow_add,
    pow_mul (-1 : ℤˣ) 2, neg_one_sq, one_pow, mul_one]

/-- The sign of the model permutation. -/
theorem modelSignStatement : ModelSignStatement := by
  intro n r _ b
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  unfold modelPerm
  rw [map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight]
  rw [Finset.prod_eq_single (Fin.last n)]
  · simp only [↓reduceIte]
    rw [sign_addRight_intCast, Finset.prod_const, Finset.card_univ, ZMod.card,
      sign_finRotate, Nat.add_sub_cancel, ← pow_mul, ← pow_add, mul_comm n]
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TiltedIsing.Impl.HoneycombParity

end
