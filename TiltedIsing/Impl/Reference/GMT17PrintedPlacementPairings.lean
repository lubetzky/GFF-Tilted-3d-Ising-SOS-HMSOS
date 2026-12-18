-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOccurrence
import TiltedIsing.Impl.RG.TruncatedExpectationConnected
import Mathlib.Tactic

/-! # Finite connected pairings at one printed vertex -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The signed terms in the first-row expansion of the finite Pfaffian.
The pair list remembers the ordered ends of every line. -/
def pfaffianTerms {α : Type*} : ℕ → List α → List (ℂ × List (α × α))
  | _, [] => [(1, [])]
  | 0, _ :: _ => []
  | fuel + 1, a :: tail =>
    (List.finRange tail.length).flatMap fun i =>
      (pfaffianTerms fuel (tail.eraseIdx i.val)).map fun t =>
        ((-1 : ℂ) ^ i.val * t.1, (a, tail.get i) :: t.2)

private theorem sum_flatMap {α : Type*} (f : α → List ℂ) (l : List α) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem planePfaffian_eq_terms {α : Type*} (C : α → α → ℂ)
    (fuel : ℕ) (fast : List α) :
    planePfaffian C fuel fast =
      ((pfaffianTerms fuel fast).map fun t =>
        t.1 * (t.2.map fun e => C e.1 e.2).prod).sum := by
  induction fuel generalizing fast with
  | zero => cases fast <;> simp [planePfaffian, pfaffianTerms]
  | succ fuel ih =>
    cases fast with
    | nil => simp [planePfaffian, pfaffianTerms]
    | cons a tail =>
      simp only [planePfaffian, pfaffianTerms, List.map_flatMap, sum_flatMap,
        List.map_map, List.finRange, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (tail.eraseIdx i.val), ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, List.map_cons, List.prod_cons]
      ac_rfl

/-- Graph of a fixed pairing at the vertex, with both ends of a
self-contraction assigned to the same child. -/
def pairingGraph {α V : Type*} (vertex : α → V) : List (α × α) → SimpleGraph V
  | [] => ⊥
  | (a, b) :: rest => SimpleGraph.edge (vertex a) (vertex b) ⊔ pairingGraph vertex rest

private theorem pairingGraph_adj_mem {α V : Type*} (vertex : α → V)
    (pairs : List (α × α)) {i j : V} (h : (pairingGraph vertex pairs).Adj i j) :
    ∃ e ∈ pairs, (i = vertex e.1 ∧ j = vertex e.2) ∨
      (i = vertex e.2 ∧ j = vertex e.1) := by
  induction pairs with
  | nil => simp [pairingGraph] at h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    change (SimpleGraph.edge (vertex a) (vertex b)).Adj i j ∨
      (pairingGraph vertex rest).Adj i j at h
    rcases h with ha | hr
    · exact ⟨(a, b), List.mem_cons_self, ((SimpleGraph.edge_adj (vertex a) (vertex b) i j).mp ha).1⟩
    · obtain ⟨e, he, hends⟩ := ih hr
      exact ⟨e, List.mem_cons_of_mem _ he, hends⟩

private theorem dist_le_walk_length_mul {V E : Type*} [PseudoMetricSpace E]
    (G : SimpleGraph V) (x : V → E) {D : ℝ}
    (hedge : ∀ i j, G.Adj i j → dist (x i) (x j) ≤ D)
    {i j : V} (p : G.Walk i j) :
    dist (x i) (x j) ≤ p.length * D := by
  induction p with
  | nil => simp
  | @cons i k j h p ih =>
    calc
      dist (x i) (x j) ≤ dist (x i) (x k) + dist (x k) (x j) := dist_triangle _ _ _
      _ ≤ D + p.length * D := add_le_add (hedge i k h) ih
      _ = _ := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]; ring

/-- If every pairing line has anchor distance at most `D`, then
any two child anchors of a connected pairing are at distance at
most the vertex count times `D`. -/
theorem dist_le_card_mul_of_pairingGraph_connected {α V E : Type*} [Fintype V]
    [PseudoMetricSpace E] (vertex : α → V) (pairs : List (α × α))
    (hc : (pairingGraph vertex pairs).reachableSetoid = ⊤) (x : V → E) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ e ∈ pairs, dist (x (vertex e.1)) (x (vertex e.2)) ≤ D)
    (i j : V) : dist (x i) (x j) ≤ Fintype.card V * D := by
  have hr : (pairingGraph vertex pairs).Reachable i j := by
    change (pairingGraph vertex pairs).reachableSetoid i j
    rw [hc]
    trivial
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine (dist_le_walk_length_mul _ x (fun u v huv => ?_) p).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le) hD)
  obtain ⟨e, he, hends | hends⟩ := pairingGraph_adj_mem vertex pairs huv
  · simpa only [hends.1, hends.2] using h e he
  · simpa only [hends.1, hends.2, dist_comm (x (vertex e.2)) (x (vertex e.1))] using h e he

private theorem pairingGraph_reachableSetoid_le_iff {α V : Type*} [Fintype V] [LinearOrder V]
    (vertex : α → V) (P : Setoid V) (pairs : List (α × α)) :
    (pairingGraph vertex pairs).reachableSetoid ≤ P ↔
      ∀ e ∈ pairs, P (vertex e.1) (vertex e.2) := by
  induction pairs with
  | nil => rw [← le_wickPartitionGraph_iff]; simp [pairingGraph]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rw [← le_wickPartitionGraph_iff]
    simp only [pairingGraph, sup_le_iff, List.forall_mem_cons]
    have hrest := (le_wickPartitionGraph_iff (pairingGraph vertex rest) P).trans ih
    rw [hrest, SimpleGraph.edge_le_iff]
    by_cases h : vertex a = vertex b <;> simp [wickPartitionGraph, h]

private theorem masked_line_product {α V : Type*} (vertex : α → V)
    (P : Setoid V) [DecidableRel P.r] (C : α → α → ℂ) (pairs : List (α × α)) :
    (pairs.map (fun e => if P (vertex e.1) (vertex e.2) then C e.1 e.2 else 0)).prod =
      if ∀ e ∈ pairs, P (vertex e.1) (vertex e.2) then (pairs.map fun e => C e.1 e.2).prod
      else 0 := by
  induction pairs with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.prod_cons, List.forall_mem_cons, ih]
    split_ifs <;> simp_all

private theorem groupedPfaffian_eq_replica_sum {α : Type*} {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin (s + 1)) (fast : List α) (F : α → PlaneField) :
    planeGroupedConnectedPfaffian C vertex fast F =
      ∑ P : Setoid (Fin (s + 1)), (wickPartitionCoefficient P : ℂ) *
        planePfaffian (fun a b =>
          if P (vertex a) (vertex b) then planeFieldCovariance C (F a) (F b) else 0)
          fast.length fast := by
  classical
  unfold planeGroupedConnectedPfaffian
  symm
  apply Fintype.sum_equiv (topOccurrence_partitionEquiv _)
  intro P
  change _ = (-1 : ℂ) ^ ((Finpartition.ofSetoid P).parts.card - 1) *
    (((Finpartition.ofSetoid P).parts.card - 1).factorial : ℂ) *
      planePfaffian (fun a b =>
        if (Finpartition.ofSetoid P).part (vertex a) = (Finpartition.ofSetoid P).part (vertex b)
        then planeFieldCovariance C (F a) (F b) else 0) fast.length fast
  rw [← gaussianOrderedPartitionCoefficient_eq_mobius,
    gaussianOrderedPartitionCoefficient_eq, topOccurrence_card_parts]
  simp only [topOccurrence_part_eq_iff]

private theorem sum_list_map_comm {α β : Type*} [Fintype β]
    (l : List α) (f : β → α → ℂ) :
    (∑ i, (l.map (f i)).sum) = (l.map fun t => ∑ i, f i t).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The grouped contraction in (6.58)–(6.59), pp. 58–59, is the
finite signed pairing sum in which only pairings connecting every
child contribute. No bound on the covariance is needed here. -/
theorem planeGroupedConnectedPfaffian_eq_connected_terms {α : Type*} {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin (s + 1)) (fast : List α) (F : α → PlaneField) :
    planeGroupedConnectedPfaffian C vertex fast F =
      ((pfaffianTerms fast.length fast).map fun t =>
        if (pairingGraph vertex t.2).reachableSetoid = ⊤ then
          t.1 * (t.2.map fun e => planeFieldCovariance C (F e.1) (F e.2)).prod
        else 0).sum := by
  classical
  rw [groupedPfaffian_eq_replica_sum]
  simp only [planePfaffian_eq_terms, ← List.sum_map_mul_left]
  rw [sum_list_map_comm]
  congr 1
  apply List.map_congr_left
  intro t _
  let B := t.1 * (t.2.map fun e => planeFieldCovariance C (F e.1) (F e.2)).prod
  trans (∑ P : Setoid (Fin (s + 1)),
      if (pairingGraph vertex t.2).reachableSetoid ≤ P then
        (wickPartitionCoefficient P : ℂ) else 0) * B
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro P _
    rw [masked_line_product vertex P (fun a b => planeFieldCovariance C (F a) (F b))]
    have he := pairingGraph_reachableSetoid_le_iff vertex P t.2
    by_cases h : (pairingGraph vertex t.2).reachableSetoid ≤ P
    · rw [if_pos (he.mp h), if_pos h]
    · rw [if_neg (fun ht => h (he.mpr ht)), if_neg h, mul_zero, mul_zero, zero_mul]
  · rw [wickPartition_connected_selection]
    split_ifs <;> simp [B]

end TiltedIsing.Impl.Reference.GMT17Printed
