-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMatchingFiber
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The periodic exceptional-edge candidates

The two-orientation matching fiber of the proof of Lemma 3.9 [`lem:periodic-unions`], on an actual
quotient support. The candidate edges are the edges excluded by deleting
one orientation; their count and the cyclic-component budget are proved.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph

attribute [local instance] Classical.propDecidable

/-- The full quotient honeycomb induced on one class support. -/
def periodicSupportGraph (n Θ₁ Θ₂ : ℕ+)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    SimpleGraph {v // v ∈ S} := (honeycombTorus n Θ₁ Θ₂).induce (S : Set _)

/-- The two-orientation remaining graph is a subgraph of the full graph. -/
theorem periodicRemainingGraph_le_support (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    periodicRemainingGraph n Θ₁ Θ₂ o S ≤ periodicSupportGraph n Θ₁ Θ₂ S := by
  intro v w h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, hi⟩

/-- Candidate exceptional edges, expressed intrinsically on the actual
finite class graph. Small quotient identifications are harmless: if an
edge survives another orientation, there is no need to delete it. -/
noncomputable def periodicExceptionalCandidates (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (Sym2 {v // v ∈ S}) := by
  classical
  exact (periodicSupportGraph n Θ₁ Θ₂ S).edgeFinset \
    (periodicRemainingGraph n Θ₁ Θ₂ o S).edgeFinset

/-- Deleting the candidates gives precisely the two-orientation
remaining graph, without a hypothesis about a matching's deletions. -/
theorem periodicSupportGraph_delete_candidates (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (periodicSupportGraph n Θ₁ Θ₂ S).deleteEdges
      (periodicExceptionalCandidates n Θ₁ Θ₂ o S : Set _) =
        periodicRemainingGraph n Θ₁ Θ₂ o S := by
  classical
  ext v w
  simp only [SimpleGraph.deleteEdges_adj, periodicExceptionalCandidates,
    Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  have h := periodicRemainingGraph_le_support n Θ₁ Θ₂ o S
  constructor
  · tauto
  · intro hvw
    exact ⟨h hvw, by tauto⟩

/-- A supported triangle has at most three quotient neighbours. -/
theorem periodicSupportGraph_degree_le_three (n Θ₁ Θ₂ : ℕ+)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (v : {v // v ∈ S}) : (periodicSupportGraph n Θ₁ Θ₂ S).degree v ≤ 3 := by
  classical
  have hfinite : ((honeycombTorus n Θ₁ Θ₂).neighborSet v.val).Finite := by
    rw [quotientHoneycomb_neighborSet]
    exact Set.finite_range _
  have h := Set.ncard_le_ncard_of_injOn Subtype.val
    (s := (periodicSupportGraph n Θ₁ Θ₂ S).neighborSet v)
    (t := (honeycombTorus n Θ₁ Θ₂).neighborSet v.val)
    (fun _ hw => hw) Subtype.val_injective.injOn hfinite
  have h3 : ((honeycombTorus n Θ₁ Θ₂).neighborSet v.val).ncard ≤ 3 := by
    rw [quotientHoneycomb_neighborSet]
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp)
  simpa only [SimpleGraph.ncard_neighborSet] using h.trans h3

/-- There are linearly many exceptional candidates. This loose absolute
bound suffices for the single global binomial entropy estimate. -/
theorem periodicExceptionalCandidates_card_le (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (periodicExceptionalCandidates n Θ₁ Θ₂ o S).card ≤ 3 * S.card := by
  classical
  have hc : (periodicExceptionalCandidates n Θ₁ Θ₂ o S).card ≤
      (periodicSupportGraph n Θ₁ Θ₂ S).edgeFinset.card :=
    Finset.card_le_card Finset.sdiff_subset
  have hd : ∑ v : {v // v ∈ S}, (periodicSupportGraph n Θ₁ Θ₂ S).degree v ≤
      3 * S.card := by
    calc
      _ ≤ ∑ _v : {v // v ∈ S}, 3 := Finset.sum_le_sum fun v _ =>
        periodicSupportGraph_degree_le_three n Θ₁ Θ₂ S v
      _ = _ := by simp [mul_comm]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hd
  omega

/-- The actual matching fiber, with its exceptional-edge cutoff, has
one independent binary decision per remaining cycle (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicSupportMatching_count (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ) :
    Nat.card (ExceptionalBudgetMatchings (periodicSupportGraph n Θ₁ Θ₂ S)
      (periodicExceptionalCandidates n Θ₁ Θ₂ o S) m) ≤
      (∑ j ∈ Finset.range (m + 1), (3 * S.card).choose j) *
        2 ^ Nat.card (CyclicComponents (periodicRemainingGraph n Θ₁ Θ₂ o S)) := by
  classical
  have h := exceptionalBudgetMatchings_card_le (periodicExceptionalCandidates n Θ₁ Θ₂ o S) m
    (by rw [periodicSupportGraph_delete_candidates]
        exact periodicRemainingGraph_ncard_neighborSet_le_two n Θ₁ Θ₂ o S)
  rw [periodicSupportGraph_delete_candidates] at h
  apply h.trans
  apply Nat.mul_le_mul_right
  exact Finset.sum_le_sum fun j _ =>
    Nat.choose_le_choose j (periodicExceptionalCandidates_card_le n Θ₁ Θ₂ o S)

end TiltedIsing.Impl.Lozenge
