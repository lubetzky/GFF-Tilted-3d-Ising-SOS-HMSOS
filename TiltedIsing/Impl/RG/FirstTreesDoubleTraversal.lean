-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRouteShortcut
import Mathlib.Tactic

/-! # Doubling a finite contraction/support tree

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A finite rooted tree is built by joining two rooted
subtrees with one edge. Its depth-first closed route visits every vertex
and has exactly twice its total stretched edge cost. Labels need not be
distinct, allowing the same site to occur in several input supports.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- A rooted finite tree with occurrence labels. `join p q` attaches the
root of `q` to the root of `p`, keeping the latter as the new root. -/
inductive FirstTreeTraversalPlan where
  | point (x : FieldOccurrence)
  | join (parent child : FirstTreeTraversalPlan)

/-- Distinguished occurrence of a rooted traversal tree. -/
@[expose] def FirstTreeTraversalPlan.root : FirstTreeTraversalPlan → FieldOccurrence
  | .point x => x
  | .join p _ => p.root

/-- Every occurrence covered by the tree, with repetitions discarded. -/
@[expose] noncomputable def FirstTreeTraversalPlan.support : FirstTreeTraversalPlan → Finset FieldOccurrence
  | .point x => {x}
  | .join p q => p.support ∪ q.support

/-- Sum of the actual stretched edge costs, each edge counted once. -/
@[expose] noncomputable def FirstTreeTraversalPlan.cost : FirstTreeTraversalPlan → ℝ
  | .point _ => 0
  | .join p q => p.cost + q.cost + occurrenceEdgeCost p.root q.root

/-- Closed depth-first traversal. Each joining edge is crossed in both
directions; all child subtrees are covered before returning to the root. -/
@[expose] def FirstTreeTraversalPlan.route : FirstTreeTraversalPlan → List FieldOccurrence
  | .point x => [x]
  | .join p q => p.route ++ q.route ++ [p.root]

private theorem route_cost_append_at (l : List FieldOccurrence) (x : FieldOccurrence)
    (r : List FieldOccurrence) :
    firstTreeRouteCost (l ++ x::r) =
      firstTreeRouteCost (l ++ [x]) + firstTreeRouteCost (x::r) := by
  induction l with
  | nil => simp [firstTreeRouteCost]
  | cons a l ih =>
    cases l with
    | nil => simp [firstTreeRouteCost]
    | cons b l =>
      simpa [firstTreeRouteCost, add_assoc] using
        (congrArg (fun t => occurrenceEdgeCost a b + t) ih)

private theorem route_cost_append_of_last (l : List FieldOccurrence) (a : FieldOccurrence)
    (h : ∃ p, l = p ++ [a]) (r : List FieldOccurrence) :
    firstTreeRouteCost (l ++ r) = firstTreeRouteCost l + firstTreeRouteCost (a::r) := by
  obtain ⟨p,rfl⟩ := h
  simpa only [List.append_assoc, List.singleton_append] using route_cost_append_at p a r

theorem FirstTreeTraversalPlan.route_starts (t : FirstTreeTraversalPlan) :
    ∃ l, t.route = t.root::l := by
  induction t with
  | point x => exact ⟨[],rfl⟩
  | join p q ih _ =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l ++ q.route ++ [p.root], by simp [route,root,hl]⟩

theorem FirstTreeTraversalPlan.route_ends (t : FirstTreeTraversalPlan) :
    ∃ l, t.route = l ++ [t.root] := by
  cases t with
  | point x => exact ⟨[],rfl⟩
  | join p q => exact ⟨p.route ++ q.route,rfl⟩

private theorem occurrence_cost_symm (a b : FieldOccurrence) :
    occurrenceEdgeCost b a = occurrenceEdgeCost a b := by
  simp only [firstTreeOccurrenceEdgeCost_eq, norm_sub_rev]

private theorem route_cost_sandwich (a b : FieldOccurrence) (l : List FieldOccurrence)
    (hhead : ∃ r, l = b::r) (hlast : ∃ r, l = r ++ [b]) :
    firstTreeRouteCost (a::(l ++ [a])) =
      2*occurrenceEdgeCost a b + firstTreeRouteCost l := by
  have ha := route_cost_append_of_last l b hlast [a]
  obtain ⟨r,hr⟩ := hhead
  have hb : firstTreeRouteCost (a::(l ++ [a])) =
      occurrenceEdgeCost a b + firstTreeRouteCost (l ++ [a]) := by
    rw [hr]
    rfl
  rw [hb,ha]
  simp only [firstTreeRouteCost,occurrence_cost_symm]
  ring

/-- The traversal covers every occurrence of the tree. -/
theorem FirstTreeTraversalPlan.mem_route (t : FirstTreeTraversalPlan)
    {x : FieldOccurrence} (hx : x ∈ t.support) : x ∈ t.route := by
  induction t with
  | point y => simpa [support,route] using hx
  | join p q ihp ihq =>
    rcases Finset.mem_union.mp hx with hp | hq
    · exact List.mem_append_left _ (List.mem_append_left _ (ihp hp))
    · exact List.mem_append_left _ (List.mem_append_right _ (ihq hq))

/-- The doubled traversal has exactly twice the original edge cost,
uniformly in the tree size and the number of repeated labels. -/
theorem FirstTreeTraversalPlan.route_cost (t : FirstTreeTraversalPlan) :
    firstTreeRouteCost t.route = 2*t.cost := by
  induction t with
  | point x => simp [route,cost,firstTreeRouteCost]
  | join p q ihp ihq =>
    have hp := route_cost_append_of_last p.route p.root p.route_ends (q.route ++ [p.root])
    have hq := route_cost_sandwich p.root q.root q.route q.route_starts q.route_ends
    simp only [route,cost,List.append_assoc] at *
    rw [hp,hq,ihp,ihq]
    ring

/-- The geometric estimate used for the first-step anchored norm: the
external spanning-tree minimum is at most twice the sum of support,
contraction and external-leg costs in a covering tree. -/
theorem firstTreeAnchoredLength_le_twice_tree (t : FirstTreeTraversalPlan)
    (S : Finset FieldOccurrence) (hS : S.Nonempty) (hcover : S ⊆ t.support) :
    anchoredTreeLength S ≤ 2*t.cost := by
  calc
    anchoredTreeLength S ≤ firstTreeRouteCost t.route :=
      firstTreeAnchoredLength_le_covering_route S hS t.route
        (fun _ hx => t.mem_route (hcover hx))
    _ = 2*t.cost := t.route_cost

end TiltedIsing.Impl.RG
