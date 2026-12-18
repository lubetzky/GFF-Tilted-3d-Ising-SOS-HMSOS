-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPartitions
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Ordered partitions and the usual cumulant coefficient

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The actual cumulant is defined by ordered surjections.
For a fixed partition, its surjections are precisely the enumerations of
its quotient blocks. Counting those enumerations gives the usual
`(-1)^(b-1) (b-1)!` coefficient, with `b` the number of blocks.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V]

/-- Ordered nonempty blocks with a prescribed underlying partition. -/
@[expose] abbrev gaussianOrderedPartitionFiber (P : Setoid V) (r : ℕ) :=
  {f : V → Fin r // Function.Surjective f ∧ Setoid.ker f = P}

/-- A surjection with kernel `P` is exactly an enumeration of `P`'s blocks. -/
@[expose] noncomputable def gaussianOrderedPartitionFiberEquiv
    (P : Setoid V) (r : ℕ) :
    gaussianOrderedPartitionFiber P r ≃ (Quotient P ≃ Fin r) where
  toFun f :=
    (Quotient.congrRight (Setoid.ext_iff.mp f.property.2.symm)).trans
      (Setoid.quotientKerEquivOfSurjective f.val f.property.1)
  invFun e := ⟨fun a => e (Quotient.mk P a),
    e.surjective.comp (Quotient.mk_surjective), by
      apply Setoid.ext
      intro a b
      exact e.injective.eq_iff.trans Quotient.eq⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    rfl
  right_inv e := by
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with
    | h a => rfl

/-- The exact number of ordered labellings of the blocks. The coefficient
is zero unless the number of labels equals the number of blocks. -/
theorem gaussianOrderedPartitionFiber_card (P : Setoid V) (r : ℕ) :
    Nat.card (gaussianOrderedPartitionFiber P r) =
      if Fintype.card (Quotient P) = r then (Fintype.card (Quotient P)).factorial else 0 := by
  rw [Nat.card_congr (gaussianOrderedPartitionFiberEquiv P r)]
  by_cases h : Fintype.card (Quotient P) = r
  · rw [if_pos h, Nat.card_eq_fintype_card]
    exact Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using h))
  · rw [if_neg h]
    haveI : IsEmpty (Quotient P ≃ Fin r) := ⟨fun e => h (by
      simpa using Fintype.card_congr e)⟩
    simp

/-- The coefficient obtained by collecting the actual ordered-partition
cumulant sum at a fixed underlying partition. -/
@[expose] noncomputable def gaussianOrderedPartitionCoefficient (P : Setoid V) : ℂ :=
  ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
    ((-1 : ℂ) ^ (r - 1) / (r : ℂ)) * Nat.card (gaussianOrderedPartitionFiber P r)

/-- Ordered-surjection cumulants have exactly the standard factorial
partition coefficient. No identification with the partition-lattice
Möbius function is assumed here. -/
theorem gaussianOrderedPartitionCoefficient_eq [Nonempty V] (P : Setoid V) :
    gaussianOrderedPartitionCoefficient P =
      (-1 : ℂ) ^ (Fintype.card (Quotient P) - 1) *
        ((Fintype.card (Quotient P) - 1).factorial : ℂ) := by
  letI : Nonempty (Quotient P) := ⟨Quotient.mk P (Classical.choice inferInstance)⟩
  let b := Fintype.card (Quotient P)
  have hb : 0 < b := Fintype.card_pos
  have hbn : b ≤ Fintype.card V :=
    Fintype.card_le_of_surjective (Quotient.mk P) Quotient.mk_surjective
  unfold gaussianOrderedPartitionCoefficient
  simp_rw [gaussianOrderedPartitionFiber_card]
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
    have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hfac : (b.factorial : ℂ) = (b : ℂ) * ((b - 1).factorial : ℂ) := by
      have he : b = b - 1 + 1 := by omega
      conv_lhs => rw [he, Nat.factorial_succ]
      norm_cast
      rw [← he]
    change ((-1 : ℂ) ^ (b - 1) / (b : ℂ)) * (b.factorial : ℂ) = _
    rw [hfac]
    change ((-1 : ℂ) ^ (b - 1) / (b : ℂ)) *
      ((b : ℂ) * ((b - 1).factorial : ℂ)) =
        (-1 : ℂ) ^ (b - 1) * ((b - 1).factorial : ℂ)
    field_simp
  · intro r _ hr
    simp [show Fintype.card (Quotient P) ≠ r by exact Ne.symm hr]
  · intro h
    exact False.elim (h (by simp [Finset.mem_erase, Finset.mem_range, hb.ne', hbn, b]))

end TiltedIsing.Impl.RG
