-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import Mathlib.Tactic

/-! # The actual Berezin cumulant as a connected Wick graph sum

Replica masking selects exactly the connected contraction
graphs of the actual covariance determinant. This supplies an algebraic
bridge to the spatial bulk-graph carrier, retaining every fermionic sign
and every external Grassmann coefficient.
-/

public section
open Classical MvPolynomial
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Incidence graph of one Wick permutation, on the actual complete
vertices. Loops contribute covariance factors but do not connect vertices.
-/
@[expose] def diracWickContractionGraph {V : Type*} {q : ℕ}
    (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, (b (σ i) = u ∧ w i = v) ∨ (b (σ i) = v ∧ w i = u)
  symm := ⟨by
    intro u v h
    obtain ⟨hne, i, hi⟩ := h
    exact ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A replica partition retains a Wick term exactly when it does not
separate any contraction in its incidence graph. -/
theorem diracWickContractionGraph_partition {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (P : Setoid V) :
    (diracWickContractionGraph b w σ).reachableSetoid ≤ P ↔ ∀ i, P (b (σ i)) (w i) := by
  rw [← le_wickPartitionGraph_iff]
  constructor
  · intro h i
    by_cases he : b (σ i) = w i
    · rw [he]
    · exact (h ⟨he, i, Or.inl ⟨rfl, rfl⟩⟩).2
  · intro h u v huv
    obtain ⟨hne, i, hi⟩ := huv
    refine ⟨hne, ?_⟩
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h i
    · exact P.symm (h i)

/-- Evaluating a replica-masked Wick monomial gives the exact incidence
compatibility indicator, including loops and repeated physical labels. -/
theorem diracWickMonomial_mask_eval {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) (P : Setoid V) :
    eval (fun _ => (1 : ℝ)) (wickPartitionMask P (gaussianMomentMonomial b w σ)) =
      if (diracWickContractionGraph b w σ).reachableSetoid ≤ P then 1 else 0 := by
  rw [diracWickContractionGraph_partition]
  simp only [gaussianMomentMonomial, map_prod, eval_partitionMask_pair]
  by_cases h : ∀ i, P (b (σ i)) (w i)
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The partition Möbius coefficients turn each Wick graph into its
connectedness indicator. This proves connected selection on the original
Wick expansion, independently of the tree interpolation representation. -/
theorem diracWickMonomial_connected_eval {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) :
    eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial (gaussianMomentMonomial b w σ)) =
      if (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then 1 else 0 := by
  simp only [wickConnectedPolynomial, map_sum, map_mul, eval_C, diracWickMonomial_mask_eval,
    mul_ite, mul_one, mul_zero]
  exact wickPartition_connected_selection _

/-- Actual replica Wick moments have the finite connected graph expansion
with precisely the original determinant signs and covariance factors. -/
theorem diracReplicaConnectedMoment_wick_graph_sum {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w C =
      ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient C σ else 0 := by
  rw [gaussianReplicaConnectedMoment_eq_polynomial]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [diracWickMonomial_connected_eval]
  split_ifs <;> simp

/-- The actual coefficient-valued Berezin cumulant of complete even
vertices is the signed connected Wick graph sum. External generators
remain in their original occurrence order. -/
theorem diracBerezinCumulant_wick_graph_sum
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (heven : ∀ i, Even (a.words i).length) :
    gaussianCovarianceJointCumulant C (a.insertion (gaussianPhysicalSourceVectors b w e)) =
      (a.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph
          (fun j : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q j)))
          (fun j : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q j))) σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient (C.submatrix b w) σ else 0) •
            ExteriorAlgebra.ιMulti ℂ t e := by
  rw [a.physical_cumulant b w e C heven, diracReplicaConnectedMoment_wick_graph_sum]

end TiltedIsing.Impl.RG
