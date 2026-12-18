-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-! # Label partitions in coefficients of a Gaussian moment logarithm

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Squarefree activity coefficients select exactly one
ordered block for each original vertex label. The result includes empty
blocks; vanishing constant moments subsequently enforces surjectivity.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The squarefree exponent vector attached to an original label set. -/
noncomputable def firstSourceLabelDegree {V : Type*} (S : Finset V) : V →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

@[simp] theorem firstSourceLabelDegree_apply {V : Type*} (S : Finset V) (v : V) :
    firstSourceLabelDegree S v = if v ∈ S then 1 else 0 := by
  classical
  simp [firstSourceLabelDegree,Finsupp.single_apply,eq_comm]

/-- An ordered assignment of blocks in which each original vertex occurs
exactly once. Empty blocks are allowed at this stage of the expansion. -/
def FirstSourceLabelPartition {V J : Type*} (S : J → Finset V) : Prop :=
  ∀ v, ∃! j, v ∈ S j

theorem firstSourceLabelDegree_sum_eq_iff {V J : Type*} [Fintype V] [Fintype J]
    (S : J → Finset V) :
    (∑ j, firstSourceLabelDegree (S j)) = firstSourceLabelDegree (Finset.univ : Finset V) ↔
      FirstSourceLabelPartition S := by
  classical
  constructor
  · intro h v
    have hv := congrArg (fun d : V →₀ ℕ => d v) h
    simp only [Finsupp.coe_finsetSum,Finset.sum_apply,firstSourceLabelDegree_apply,
      Finset.mem_univ,ite_true] at hv
    have hc : (Finset.univ.filter fun j => v ∈ S j).card = 1 := by
      simpa only [Finset.card_filter] using hv
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
    refine ⟨j,?_,?_⟩
    · have := Finset.mem_singleton_self j
      rw [← hj] at this
      exact (Finset.mem_filter.mp this).2
    · intro k hk
      have : k ∈ Finset.univ.filter fun j => v ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      rw [hj] at this
      exact Finset.mem_singleton.mp this
  · intro h
    ext v
    obtain ⟨j,hj,hunique⟩ := h v
    simp only [Finsupp.coe_finsetSum,Finset.sum_apply,firstSourceLabelDegree_apply,
      Finset.mem_univ,ite_true]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      simp only [show v ∉ S k from fun hk => hkj (hunique k hk),ite_false]
    · simp

/-- Fibers of a label assignment give its ordered partition. -/
noncomputable def firstSourceLabelFibers {V J : Type*} [Fintype V]
    (f : V → J) (j : J) : Finset V := Finset.univ.filter fun v => f v = j

theorem firstSourceLabelFibers_partition {V J : Type*} [Fintype V] (f : V → J) :
    FirstSourceLabelPartition (firstSourceLabelFibers f) := by
  intro v
  refine ⟨f v,by simp [firstSourceLabelFibers],?_⟩
  intro j hj
  exact ((Finset.mem_filter.mp hj).2).symm

/-- Ordered label partitions are in bijection with all assignments of
vertices to blocks. This keeps every original label, rather than merely
counting the block sizes. -/
noncomputable def firstSourceLabelPartitionEquiv {V J : Type*} [Fintype V] :
    (V → J) ≃ {S : J → Finset V // FirstSourceLabelPartition S} where
  toFun f := ⟨firstSourceLabelFibers f,firstSourceLabelFibers_partition f⟩
  invFun S v := Classical.choose (ExistsUnique.exists (S.property v))
  left_inv f := by
    funext v
    exact (ExistsUnique.unique (firstSourceLabelFibers_partition f v)
      (Classical.choose_spec (ExistsUnique.exists (firstSourceLabelFibers_partition f v)))
      (by simp [firstSourceLabelFibers]))
  right_inv S := by
    apply Subtype.ext
    funext j
    apply Finset.ext
    intro v
    simp only [firstSourceLabelFibers,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      rw [← h]
      exact Classical.choose_spec (ExistsUnique.exists (S.property v))
    · intro hv
      exact ExistsUnique.unique (S.property v)
        (Classical.choose_spec (ExistsUnique.exists (S.property v))) hv

end TiltedIsing.Impl.RG
