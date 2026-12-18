-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCumulantPartitions
public import TiltedIsing.Impl.RG.TruncatedExpectationSurjectionCancellation
import Mathlib.Tactic

/-! # Ordered partitions and coarsening counts

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Surjections compatible with a partition factor uniquely
through its quotient. This identifies the coarsening sum appearing in
partition Möbius inversion with the proved finite surjection counts.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Surjections constant on every block of `P` are exactly surjections of
its quotient block carrier. -/
@[expose] noncomputable def gaussianCompatibleSurjectionsEquiv (P : Setoid V) (r : ℕ) :
    {f : V → Fin r // Function.Surjective f ∧ P ≤ Setoid.ker f} ≃
      GaussianSurjections (Quotient P) (Fin r) where
  toFun f := ⟨Quotient.lift f.val (fun _ _ h => f.property.2 h), by
    intro j
    obtain ⟨i, hi⟩ := f.property.1 j
    exact ⟨Quotient.mk P i, hi⟩⟩
  invFun f := ⟨fun i => f.val (Quotient.mk P i),
    f.property.comp Quotient.mk_surjective,
    fun _ _ h => congrArg f.val (Quotient.sound h)⟩
  left_inv f := by apply Subtype.ext; funext i; rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    induction i using Quotient.inductionOn with
    | h i => rfl

/-- The number of compatible ordered partitions depends exactly on the
number of quotient blocks. -/
theorem gaussianCompatibleSurjections_card (P : Setoid V) (r : ℕ) :
    Nat.card {f : V → Fin r // Function.Surjective f ∧ P ≤ Setoid.ker f} =
      gaussianSurjectionCount (Fintype.card (Quotient P)) r := by
  rw [Nat.card_congr (gaussianCompatibleSurjectionsEquiv P r)]
  exact Nat.card_congr (gaussianSurjectionsEquiv (Fintype.equivFin (Quotient P))
    (Equiv.refl _))

private theorem gaussian_card_subtype_sum {A : Type*} [Fintype A] (p : A → Prop) :
    Nat.card {a // p a} = ∑ a : A, if p a then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter]

/-- Summing the numbers of ordered labellings over all coarsenings counts
exactly the compatible surjections. -/
theorem gaussianOrderedPartition_coarsening_count (P : Setoid V) (r : ℕ) :
    (∑ Q : Setoid V, if P ≤ Q then Nat.card (gaussianOrderedPartitionFiber Q r) else 0) =
      gaussianSurjectionCount (Fintype.card (Quotient P)) r := by
  rw [← gaussianCompatibleSurjections_card P r]
  simp_rw [gaussian_card_subtype_sum]
  calc
    _ = ∑ Q : Setoid V, ∑ f : V → Fin r,
        if P ≤ Q then (if Function.Surjective f ∧ Setoid.ker f = Q then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs
      · apply Finset.sum_congr
        · ext; simp
        · intro a _; split_ifs <;> rfl
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : Function.Surjective f
      · simp only [hf, true_and]
        trans ∑ Q : Setoid V, if Setoid.ker f = Q then
          (if P ≤ Setoid.ker f then 1 else 0) else 0
        · apply Finset.sum_congr rfl
          intro Q _
          by_cases hQ : Setoid.ker f = Q
          · subst Q
            simp
          · simp [hQ]
        · simp
      · simp [hf]

/-- The coarsening sum of collected ordered-partition coefficients is the
finite logarithmic surjection sum on the quotient carrier. This is the
numerical side of partition Möbius inversion. -/
theorem gaussianOrderedPartitionCoefficient_coarsening_sum (P : Setoid V) :
    (∑ Q : Setoid V, if P ≤ Q then gaussianOrderedPartitionCoefficient Q else 0) =
      ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
        ((-1 : ℂ) ^ (r - 1) / (r : ℂ)) *
          (gaussianSurjectionCount (Fintype.card (Quotient P)) r : ℂ) := by
  unfold gaussianOrderedPartitionCoefficient
  calc
    _ = ∑ Q : Setoid V,
        ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
          ((-1 : ℂ) ^ (r - 1) / (r : ℂ)) *
            (if P ≤ Q then (Nat.card (gaussianOrderedPartitionFiber Q r) : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast gaussianOrderedPartition_coarsening_count P r

end TiltedIsing.Impl.RG
