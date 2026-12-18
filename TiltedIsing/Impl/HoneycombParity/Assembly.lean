-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.Impl.Dimers.ExternalAdaptersParity
public import TiltedIsing.Impl.HoneycombParity.PeriodLabels

/-!
# Statements for the honeycomb-parity input

`ModelConjugacyStatement` is the statement on moved coordinates versus the model permutation on
`Fin (n+1) × ZMod r`, `ModelSignStatement` is the sign of the model permutation,
and `SignFormulaStatement` is their combination. The conditional helper
`honeycombTorusParitySignInput_of_signFormula` derives
`HoneycombTorusParitySignInput` from `SignFormulaStatement`; it is not a source result.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- The model permutation on `Fin (n + 1) × ZMod r`: advance the slice, and on wraparound shift
the height label by `-b`. -/
def modelPerm (n r : ℕ) (b : ℤ) : Equiv.Perm (Fin (n + 1) × ZMod r) :=
  Equiv.prodCongrLeft (fun _ : ZMod r => finRotate (n + 1)) *
    Equiv.prodCongrRight (fun c : Fin (n + 1) =>
      if c = Fin.last n then Equiv.addRight (-(b : ZMod r)) else 1)

/-- On the moved black coordinates, the black-to-white permutation is conjugate to
the model permutation, for `r = diagDrop > 0` and `b = H(u)`. -/
def ModelConjugacyStatement : Prop :=
  ∀ (L : AddSubgroup HexCoord) (hL : ∀ v, Function.Injective (quotientNeighbor L v))
    (Mt : HoneycombTorusMatching L) (n k : ℕ) (u : HexCoord), IsSkewBasis L (n + 1) k u →
    ∀ r : ℕ, diagDrop (Mt.lift_of_injective hL) k = r → 0 < r →
    ∀ b : ℤ, matchingHeight (Mt.lift_of_injective hL) u = b →
    ∃ e : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q} ≃ Fin (n + 1) × ZMod r,
      ∀ q : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q},
        ∃ q' : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q},
          q'.1 = torusMatchingPerm Mt q.1 ∧ e q' = modelPerm n r b (e q)

/-- The sign of the model permutation. -/
def ModelSignStatement : Prop :=
  ∀ (n r : ℕ) [NeZero r] (b : ℤ),
    Equiv.Perm.sign (modelPerm n r b) = (-1 : ℤˣ) ^ (r * n + (r + 1) * b.natAbs)

/-- The sign formula for a torus matching, in terms of the skew basis data
`(n + 1, k, u)`, `r = diagDrop` and `b = H(u)`. -/
def SignFormulaStatement : Prop :=
  ∀ (L : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ L)] [DecidableEq (HexCoord ⧸ L)]
    (hL : ∀ v, Function.Injective (quotientNeighbor L v))
    (Mt : HoneycombTorusMatching L) (n k : ℕ) (u : HexCoord), IsSkewBasis L (n + 1) k u →
    Equiv.Perm.sign (torusMatchingPerm Mt) =
      (-1 : ℤˣ) ^ ((diagDrop (Mt.lift_of_injective hL) k).toNat * n +
        ((diagDrop (Mt.lift_of_injective hL) k).toNat + 1) *
          (matchingHeight (Mt.lift_of_injective hL) u).natAbs)

/-- The exponent of the sign formula only matters modulo two. -/
theorem neg_one_pow_exponent_congr (r r' b b' n : ℕ) (hr : r % 2 = r' % 2) (hb : b % 2 = b' % 2) :
    (-1 : ℤˣ) ^ (r * n + (r + 1) * b) = (-1 : ℤˣ) ^ (r' * n + (r' + 1) * b') := by
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) (r' * n + _)]
  have : r * n + (r + 1) * b ≡ r' * n + (r' + 1) * b' [MOD 2] :=
    Nat.ModEq.add (Nat.ModEq.mul_right n hr) (Nat.ModEq.mul (Nat.ModEq.add_right 1 hr) hb)
  rw [this]

/-- Conditional: the sign formula implies the honeycomb-parity input, because its exponent depends
only on the parities of `r` and `b`, which are fixed by the evenness premise at `(k, k)` and
`u`. -/
theorem honeycombTorusParitySignInput_of_signFormula (h : SignFormulaStatement) :
    HoneycombTorusParitySignInput := by
  intro L _ _ hL M N hpar
  obtain ⟨d, k, u, hb⟩ := exists_isSkewBasis L
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := hb.1; omega⟩
  rw [h L hL M n k u hb, h L hL N n k u hb]
  have h1 : Even (matchingHeight (M.lift_of_injective hL) ((k : ℤ), (k : ℤ)) -
      matchingHeight (N.lift_of_injective hL) ((k : ℤ), (k : ℤ))) := hpar ⟨_, hb.2.2.2.1⟩
  have h2 : Even (matchingHeight (M.lift_of_injective hL) u -
      matchingHeight (N.lift_of_injective hL) u) := hpar ⟨u, hb.2.2.1⟩
  have n1 := diagDrop_nonneg (M.lift_of_injective hL) k
  have n2 := diagDrop_nonneg (N.lift_of_injective hL) k
  simp only [diagDrop] at n1 n2 ⊢
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := h2
  exact neg_one_pow_exponent_congr _ _ _ _ n (by omega) (by omega)

end TiltedIsing.Impl.HoneycombParity

end
