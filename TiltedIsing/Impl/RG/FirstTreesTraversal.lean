-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSpatial
import Mathlib.Tactic

/-! # Covering routes and the actual anchored spanning-tree length

Infrastructure for Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Repeated visits, including repeated
visits to fields at the same site, are permitted. The graph extracted
from a covering route is connected; a spanning subtree costs no more
than the route. Thus this estimate controls the norm's minimum
over spanning trees, rather than a surrogate distance.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Consecutive unordered edges of a route, with multiplicities retained. -/
@[expose] def firstTreeRouteEdges {A : Type*} (l : List A) : List (Sym2 A) :=
  (l.zip l.tail).map (fun p => s(p.1,p.2))

theorem firstTreeRouteEdges_cons_cons {A : Type*} (x y : A) (l : List A) :
    firstTreeRouteEdges (x::y::l) = s(x,y)::firstTreeRouteEdges (y::l) := rfl

/-- The simple graph of consecutive visits, discarding loops and repeated
edges. Removing these multiplicities only decreases nonnegative costs. -/
@[expose] def firstTreeRouteGraph {A : Type*} (l : List A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ s(x,y) ∈ firstTreeRouteEdges l
  symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

theorem firstTreeRouteGraph_tail_le {A : Type*} (x : A) (l : List A) :
    firstTreeRouteGraph l ≤ firstTreeRouteGraph (x::l) := by
  intro y z h
  refine ⟨h.1, ?_⟩
  cases l with
  | nil => simpa [firstTreeRouteEdges] using h.2
  | cons a l => exact List.mem_cons_of_mem _ h.2

private theorem route_head_reachable {A : Type*} (a : A) (l : List A) {z : A}
    (hz : z ∈ a::l) : (firstTreeRouteGraph (a::l)).Reachable a z := by
  induction l generalizing a with
  | nil => have hza : z = a := by simpa using hz
           subst z; exact .refl a
  | cons b l ih =>
    rcases List.mem_cons.mp hz with hza | hz
    · subst z; exact .refl a
    · have hab : (firstTreeRouteGraph (a::b::l)).Reachable a b := by
        by_cases heq : a = b
        · subst b; exact .refl a
        · exact SimpleGraph.Adj.reachable ⟨heq, by simp [firstTreeRouteEdges]⟩
      exact hab.trans ((ih b hz).mono (firstTreeRouteGraph_tail_le a (b::l)))

/-- Every pair of visited vertices is connected, even when the route
revisits a vertex. -/
theorem firstTreeRouteGraph_reachable {A : Type*} (l : List A) {x y : A}
    (hx : x ∈ l) (hy : y ∈ l) : (firstTreeRouteGraph l).Reachable x y := by
  cases l with
  | nil => simp at hx
  | cons a l => exact (route_head_reachable a l hx).symm.trans (route_head_reachable a l hy)

/-- A route visiting the entire carrier gives a connected graph. -/
theorem firstTreeRouteGraph_connected {A : Type*} [Nonempty A]
    (l : List A) (hl : ∀ x, x ∈ l) : (firstTreeRouteGraph l).Connected :=
  ⟨fun x y => firstTreeRouteGraph_reachable l (hl x) (hl y)⟩

/-- Length of a route using the source's exact stretched Euclidean cost.
The empty and singleton routes have length zero. -/
@[expose] noncomputable def firstTreeRouteCost : List FieldOccurrence → ℝ
  | [] => 0
  | [_] => 0
  | x::y::l => occurrenceEdgeCost x y + firstTreeRouteCost (y::l)

theorem firstTreeRouteCost_nonneg (l : List FieldOccurrence) :
    0 ≤ firstTreeRouteCost l := by
  induction l using firstTreeRouteCost.induct with
  | case1 => exact le_rfl
  | case2 x => exact le_rfl
  | case3 x y l ih => exact add_nonneg (firstTreeOccurrenceEdgeCost_nonneg _ _) ih

private theorem route_edge_cost_nonneg {S : Finset FieldOccurrence}
    (e : Sym2 {x // x ∈ S}) : 0 ≤ supportTreeEdgeCost e := by
  induction e using Sym2.inductionOn
  exact firstTreeOccurrenceEdgeCost_nonneg _ _

private theorem route_edge_cost_sum {S : Finset FieldOccurrence}
    (l : List {x // x ∈ S}) :
    ((firstTreeRouteEdges l).map supportTreeEdgeCost).sum =
      firstTreeRouteCost (l.map Subtype.val) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa [firstTreeRouteEdges_cons_cons, firstTreeRouteCost,
        supportTreeEdgeCost] using congrArg (fun r => occurrenceEdgeCost x.val y.val + r) ih

private theorem sum_route_toFinset_le {A : Type*} [DecidableEq A] (l : List A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) : (∑ a ∈ l.toFinset, f a) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ l.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem ha,
        List.map_cons, List.sum_cons]
      exact ih.trans (le_add_of_nonneg_left (hf a))
    · simpa only [List.toFinset_cons, Finset.sum_insert ha,
        List.map_cons, List.sum_cons] using (add_le_add (le_refl (f a)) ih)

/-- A covering route bounds the actual minimum spanning-tree length.
No distinctness assumption or factor depending on the number of visits
is needed. -/
theorem firstTreeAnchoredLength_le_route (S : Finset FieldOccurrence)
    (hS : S.Nonempty) (l : List {x // x ∈ S}) (hl : ∀ x, x ∈ l) :
    anchoredTreeLength S ≤ firstTreeRouteCost (l.map Subtype.val) := by
  letI : Nonempty {x // x ∈ S} := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  obtain ⟨T, hTG, hT⟩ := (firstTreeRouteGraph_connected l hl).exists_isTree_le
  obtain ⟨_, _, _, hmin⟩ := anchoredTreeLength_attains_minimum S hS
  apply (hmin T hT).trans
  have hsub : T.edgeFinset ⊆ (firstTreeRouteEdges l).toFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : T.Adj x y := by simpa using he
      exact List.mem_toFinset.mpr (hTG hxy).2
  calc
    supportTreeCost S T ≤ ∑ e ∈ (firstTreeRouteEdges l).toFinset,
        supportTreeEdgeCost e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => route_edge_cost_nonneg e)
    _ ≤ ((firstTreeRouteEdges l).map supportTreeEdgeCost).sum := by
      exact sum_route_toFinset_le (firstTreeRouteEdges l) (supportTreeEdgeCost (S := S))
        (route_edge_cost_nonneg (S := S))
    _ = _ := route_edge_cost_sum l

end TiltedIsing.Impl.RG
