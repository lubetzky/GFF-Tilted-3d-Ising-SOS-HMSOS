-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOrderedPartitions
public import TiltedIsing.Impl.RG.TruncatedExpectationCumulant
import Mathlib.Tactic

/-! # Regrouping the actual cumulant by underlying partitions

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. This is an exact reindexing of the existing actual Berezin
joint cumulant, retaining the external exterior-algebra coefficients and
every block enumeration. In particular no commutativity of odd external
coefficients is assumed in regrouping the finite sum.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Reindex a sum over ordered nonempty partitions as a sum over
underlying partitions and their enumerations, for arbitrary additive
coefficient groups. -/
theorem gaussian_sum_surjections_by_partition {A : Type*} [AddCommMonoid A]
    (r : ℕ) (a : (V → Fin r) → A) :
    (∑ f : V → Fin r, if Function.Surjective f then a f else 0) =
      ∑ P : Setoid V, ∑ e : Quotient P ≃ Fin r, a (fun i => e (Quotient.mk P i)) := by
  calc
    _ = ∑ P : Setoid V, ∑ f : V → Fin r,
        if Function.Surjective f ∧ Setoid.ker f = P then a f else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : Function.Surjective f <;> simp [hf]
    _ = ∑ P : Setoid V, ∑ f : gaussianOrderedPartitionFiber P r, a f.val := by
      apply Finset.sum_congr rfl
      intro P _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp [gaussianOrderedPartitionFiber]) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P _
      apply Fintype.sum_equiv (gaussianOrderedPartitionFiberEquiv P r)
      intro f
      rfl

/-- The original ordered-partition cumulant is the sum of its actual
partition moments with all enumerations retained. This identity holds for
arbitrary insertions, without evenness assumptions or replacement of the
Berezin functional by a determinant-defined cumulant. -/
theorem gaussianJointCumulant_eq_partition_enumerations {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianJointCumulant K hK X =
      ∑ P : Setoid V,
        ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
          (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
            ∑ e : Quotient P ≃ Fin r,
              (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
                (Finset.univ.filter fun i => e (Quotient.mk P i) = j)).prod := by
  unfold gaussianJointCumulant
  trans ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
    (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
      ∑ P : Setoid V, ∑ e : Quotient P ≃ Fin r,
        (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
          (Finset.univ.filter fun i => e (Quotient.mk P i) = j)).prod
  · apply Finset.sum_congr rfl
    intro r _
    congr 1
    exact gaussian_sum_surjections_by_partition r (fun f =>
      (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
        (Finset.univ.filter fun i => f i = j)).prod)
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]

end TiltedIsing.Impl.RG
