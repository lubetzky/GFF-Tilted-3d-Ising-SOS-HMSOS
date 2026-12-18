-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialMultiplicity
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! # Child-field shuffles and rooted kernel factorials

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] and the endpoint norm. The aggregate
field factorial is related to the product of the child factorials by
counting permutations modulo permutations within individual children.
Choosing the distinguished occurrence in each child converts f! to the
source's rooted-kernel factorial (f-1)!. These identities do not identify
the full set of compatible GN field selections.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Interleavings of the ordered child field blocks, modulo permutations
within each child block (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). A slot is a child index together
with an occurrence index, so equal spatial positions remain distinct. -/
@[expose] def ShortMemoryChildFieldShuffle {I : Type*} (f : I → ℕ) :=
  Equiv.Perm (Σ i, Fin (f i)) ⧸
    (Equiv.Perm.sigmaCongrRightHom (fun i => Fin (f i))).range

/-- Actual shuffle count times the product of child field factorials is
exactly the aggregate factorial. No multinomial factor is dropped. -/
theorem shortMemory_child_field_shuffle_factorial
    {I : Type*} [Fintype I] (f : I → ℕ) :
    Nat.card (ShortMemoryChildFieldShuffle f) * ∏ i, Nat.factorial (f i) =
      Nat.factorial (∑ i, f i) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Equiv.Perm.sigmaCongrRightHom (fun i => Fin (f i))).range
  simpa only [ShortMemoryChildFieldShuffle, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_sigma, Fintype.card_fin,
    Equiv.Perm.sigmaCongrRightHom.card_range, Fintype.card_pi] using h.symm

/-- Each child contributes one distinguished occurrence and its rooted
kernel factorial. Together these are exactly the unrooted factorial in
the shuffle identity (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem shortMemory_rooted_child_factorials
    {I : Type*} [Fintype I] (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i) * (∏ i, Nat.factorial (f i - 1)) = ∏ i, Nat.factorial (f i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => Nat.mul_factorial_pred (Nat.ne_of_gt (hf i)))

/-- The aggregate field factorial pays the shuffle of the children, their
root choices, and the source's product of nonroot factorials exactly. -/
theorem shortMemory_rooted_shuffle_factorial
    {I : Type*} [Fintype I] (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    Nat.card (ShortMemoryChildFieldShuffle f) *
      ((∏ i, f i) * ∏ i, Nat.factorial (f i - 1)) =
        Nat.factorial (∑ i, f i) := by
  rw [shortMemory_rooted_child_factorials f hf]
  exact shortMemory_child_field_shuffle_factorial f

/-- The normalized shuffle/root weight is one. This is an exact identity
for arbitrary child count and field degrees, including one-field blocks.
-/
theorem shortMemory_rooted_shuffle_normalized
    {I : Type*} [Fintype I] (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    (Nat.card (ShortMemoryChildFieldShuffle f) : ℝ) *
      (((∏ i, f i) : ℕ) * ∏ i, Nat.factorial (f i - 1) : ℕ) /
        (Nat.factorial (∑ i, f i) : ℝ) = 1 := by
  have h := shortMemory_rooted_shuffle_factorial f hf
  have hr : (Nat.card (ShortMemoryChildFieldShuffle f) : ℝ) *
      (((∏ i, f i) : ℕ) * ∏ i, Nat.factorial (f i - 1) : ℕ) =
        (Nat.factorial (∑ i, f i) : ℝ) := by exact_mod_cast h
  rw [hr]
  exact div_self (by positivity)

end TiltedIsing.Impl.RG
