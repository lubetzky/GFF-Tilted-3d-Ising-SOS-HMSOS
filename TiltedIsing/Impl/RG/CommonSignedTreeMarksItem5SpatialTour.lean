-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetwork
import Mathlib.Tactic

/-! # Traversing joint spatial covers -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped List

/-- The total square-root edge cost of visiting the listed sites, starting at a given site. -/
noncomputable def item5SpatialWalkCost {X : Type*} [PseudoMetricSpace X]
    (a : X) : List X → ℝ
  | [] => 0
  | b :: l => Real.sqrt (dist a b) + item5SpatialWalkCost b l

theorem item5SpatialWalkCost_nonneg {X : Type*} [PseudoMetricSpace X] (a : X) (l : List X) :
    0 ≤ item5SpatialWalkCost a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact add_nonneg (Real.sqrt_nonneg _) (ih b)

private theorem sqrt_dist_triangle {X : Type*} [PseudoMetricSpace X] (a b c : X) :
    Real.sqrt (dist a c) ≤ Real.sqrt (dist a b) + Real.sqrt (dist b c) := by
  refine (Real.sqrt_le_sqrt (dist_triangle a b c)).trans ?_
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (dist_nonneg (x := a) (y := b)),
    Real.sq_sqrt (dist_nonneg (x := b) (y := c)),
    mul_nonneg (Real.sqrt_nonneg (dist a b)) (Real.sqrt_nonneg (dist b c))]

private theorem walkCost_start_le {X : Type*} [PseudoMetricSpace X]
    (a b : X) (l : List X) :
    item5SpatialWalkCost a l ≤ Real.sqrt (dist a b) + item5SpatialWalkCost b l := by
  cases l with
  | nil => simp [item5SpatialWalkCost]
  | cons c l =>
    simp only [item5SpatialWalkCost]
    linarith [sqrt_dist_triangle a b c]

/-- Shortcutting any subset of successive visits decreases the walk cost. -/
theorem item5SpatialWalkCost_sublist {X : Type*} [PseudoMetricSpace X]
    {l l' : List X} (h : l <+ l') (a : X) :
    item5SpatialWalkCost a l ≤ item5SpatialWalkCost a l' := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons b h ih =>
    exact (ih a).trans (walkCost_start_le a b _)
  | cons_cons b h ih =>
    simpa only [item5SpatialWalkCost] using add_le_add_right (ih b) (Real.sqrt (dist a b))

private theorem walkCost_append {X : Type*} [PseudoMetricSpace X]
    (a : X) (l r : List X) :
    item5SpatialWalkCost a (l ++ r) =
      item5SpatialWalkCost a l + item5SpatialWalkCost (l.getLast?.getD a) r := by
  induction l generalizing a with
  | nil => simp [item5SpatialWalkCost]
  | cons b l ih =>
    cases l with
    | nil => simp [item5SpatialWalkCost]
    | cons c l =>
      have he : ((c :: l).getLast?.getD b) = (c :: l).getLast?.getD a := by
        simp only [List.getLast?_cons, Option.getD_some]
      change Real.sqrt (dist a b) + item5SpatialWalkCost b ((c :: l) ++ r) = _
      rw [ih b, he, List.getLast?_cons_cons]
      change _ = (Real.sqrt (dist a b) + item5SpatialWalkCost b (c :: l)) +
        item5SpatialWalkCost ((c :: l).getLast?.getD a) r
      ring

private theorem walkCost_le_length_mul_diam {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) {a : X} (ha : a ∈ S) (l : List X)
    (hl : ∀ b ∈ l, b ∈ S) :
    item5SpatialWalkCost a l ≤ l.length * Real.sqrt (Metric.diam (S : Set X)) := by
  induction l generalizing a with
  | nil => simp [item5SpatialWalkCost]
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have hdist := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded ha hb
    simp only [item5SpatialWalkCost, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [Real.sqrt_le_sqrt hdist, ih hb (fun c hc => hl c (List.mem_cons_of_mem _ hc))]

private theorem exists_spliced_tour {X : Type*} [PseudoMetricSpace X]
    {a b : X} {l r : List X} (hb : b ∈ l)
    (hl : l.getLast? = some a) (hr : r.getLast? = some b) :
    ∃ t : List X, t.getLast? = some a ∧ l ⊆ t ∧ r ⊆ t ∧
      item5SpatialWalkCost a t = item5SpatialWalkCost a l + item5SpatialWalkCost b r := by
  obtain ⟨p, q, rfl, _⟩ := List.eq_append_cons_of_mem hb
  refine ⟨p ++ [b] ++ r ++ q, ?_, ?_, ?_, ?_⟩
  · have hpr : (p ++ [b] ++ r).getLast? = some b := by
      simp [List.getLast?_append, List.getLast?_cons, hr]
    simp only [List.getLast?_append, hpr, List.getLast?_singleton] at hl ⊢
    simpa [List.getLast?_cons] using hl
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  · intro x hx
    simp [hx]
  · have hpr : (p ++ [b] ++ r).getLast? = some b := by
      simp [List.getLast?_append, List.getLast?_cons, hr]
    rw [walkCost_append a (p ++ [b] ++ r) q, hpr, Option.getD_some,
      walkCost_append a (p ++ [b]) r]
    have hp : (p ++ [b]).getLast? = some b := by simp [List.getLast?_append]
    rw [hp, Option.getD_some, show p ++ b :: q = (p ++ [b]) ++ q by simp,
      walkCost_append a (p ++ [b]) q, hp, Option.getD_some]
    ring

/-- A connected cover has a closed walk from any covered site. A block uses
at most five visits, including the closing visit. At a join, splice the
second closed walk into the first at a shared site. -/
theorem WickSpatialNetwork.exists_closedWalk {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] {S : Finset X} {c : ℝ} (h : WickSpatialNetwork S c)
    {a : X} (ha : a ∈ S) :
    ∃ l : List X, l.getLast? = some a ∧ (∀ x ∈ S, x ∈ l) ∧
      item5SpatialWalkCost a l ≤ 5 * c := by
  induction h generalizing a with
  | block S hcard =>
    refine ⟨S.toList ++ [a], by simp [List.getLast?_append],
      fun x hx => List.mem_append_left _ (Finset.mem_toList.mpr hx), ?_⟩
    refine (walkCost_le_length_mul_diam S ha _ ?_).trans ?_
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact Finset.mem_toList.mp hb
      · simpa using (List.mem_singleton.mp hb ▸ ha : b ∈ S)
    · simp only [List.length_append, Finset.length_toList, List.length_singleton]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show S.card + 1 ≤ 5 by omega)) (Real.sqrt_nonneg _)
  | @join S T u v hi _ _ ihS ihT =>
    obtain ⟨b, hb⟩ := hi
    obtain ⟨hbS, hbT⟩ := Finset.mem_inter.mp hb
    rcases Finset.mem_union.mp ha with haS | haT
    · obtain ⟨l, hl, hlS, hcost⟩ := ihS haS
      obtain ⟨r, hr, hrT, hcost'⟩ := ihT hbT
      obtain ⟨t, ht, htL, htR, htCost⟩ := exists_spliced_tour (hlS b hbS) hl hr
      exact ⟨t, ht, fun x hx => (Finset.mem_union.mp hx).elim
        (fun hx => htL (hlS x hx)) (fun hx => htR (hrT x hx)), by linarith⟩
    · obtain ⟨l, hl, hlT, hcost⟩ := ihT haT
      obtain ⟨r, hr, hrS, hcost'⟩ := ihS hbS
      obtain ⟨t, ht, htL, htR, htCost⟩ := exists_spliced_tour (hlT b hbT) hl hr
      exact ⟨t, ht, fun x hx => (Finset.mem_union.mp hx).elim
        (fun hx => htR (hrS x hx)) (fun hx => htL (hlT x hx)), by linarith⟩

end TiltedIsing.Impl.RG.Packet3
