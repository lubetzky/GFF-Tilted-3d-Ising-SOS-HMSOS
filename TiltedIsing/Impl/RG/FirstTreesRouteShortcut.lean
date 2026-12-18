-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesTraversal
import Mathlib.Tactic

/-! # Shortcutting a covering traversal to its external occurrences

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]: the traversal may contain arbitrarily many internal
vertices. Deleting these vertices cannot increase its stretched length.
Combined with the spanning-subtree construction, this bounds the actual
external minimum tree length without a factor depending on field degree.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

theorem firstTreeRouteCost_le_cons (a : FieldOccurrence) (l : List FieldOccurrence) :
    firstTreeRouteCost l ≤ firstTreeRouteCost (a::l) := by
  cases l with
  | nil => exact le_rfl
  | cons b l =>
    cases l with
    | nil => simpa [firstTreeRouteCost] using firstTreeOccurrenceEdgeCost_nonneg a b
    | cons c l =>
      exact le_add_of_nonneg_left (firstTreeOccurrenceEdgeCost_nonneg a b)

/-- Shortcutting a single internal vertex pays only the two adjacent
edges of the original route. -/
theorem firstTreeRouteCost_delete_middle (a b : FieldOccurrence)
    (l : List FieldOccurrence) :
    firstTreeRouteCost (a::l) ≤ firstTreeRouteCost (a::b::l) := by
  cases l with
  | nil => simpa [firstTreeRouteCost] using firstTreeOccurrenceEdgeCost_nonneg a b
  | cons c l =>
    change occurrenceEdgeCost a c + firstTreeRouteCost (c::l) ≤
      occurrenceEdgeCost a b + (occurrenceEdgeCost b c + firstTreeRouteCost (c::l))
    linarith [firstTreeOccurrenceEdgeCost_triangle a b c]

private theorem route_cost_cons_sublist (a : FieldOccurrence)
    {l l' : List FieldOccurrence} (h : l.Sublist l') :
    firstTreeRouteCost (a::l) ≤ firstTreeRouteCost (a::l') := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons b h ih =>
    exact (ih a).trans (firstTreeRouteCost_delete_middle a b _)
  | cons_cons b h ih =>
    change occurrenceEdgeCost a b + firstTreeRouteCost (b::_) ≤
      occurrenceEdgeCost a b + firstTreeRouteCost (b::_)
    exact add_le_add le_rfl (ih b)

/-- Any subsequence of a route, in particular its visits to the external
field occurrences, has no greater stretched length. -/
theorem firstTreeRouteCost_sublist {l l' : List FieldOccurrence} (h : l.Sublist l') :
    firstTreeRouteCost l ≤ firstTreeRouteCost l' := by
  induction h with
  | slnil => exact le_rfl
  | cons b h ih => exact ih.trans (firstTreeRouteCost_le_cons b _)
  | cons_cons b h ih => exact route_cost_cons_sublist b h

/-- A traversal covering a nonempty external support bounds its actual
spanning-tree minimum. Internal vertices and repeated visits are allowed
and impose no loss in the constant. -/
theorem firstTreeAnchoredLength_le_covering_route (S : Finset FieldOccurrence)
    (hS : S.Nonempty) (l : List FieldOccurrence)
    (hcover : ∀ x ∈ S, x ∈ l) : anchoredTreeLength S ≤ firstTreeRouteCost l := by
  let q := l.filter (fun x => x ∈ S)
  have hq : ∀ x ∈ q, x ∈ S := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  let r : List {x // x ∈ S} := q.attach.map (fun x => ⟨x.val,hq x.val x.property⟩)
  have hr : ∀ x : {x // x ∈ S}, x ∈ r := by
    intro x
    have hx : x.val ∈ q := List.mem_filter.mpr ⟨hcover x.val x.property,decide_eq_true x.property⟩
    exact List.mem_map.mpr ⟨⟨x.val,hx⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  have hmap : r.map Subtype.val = q := by
    simp only [r, List.map_map, Function.comp_def]
    change q.attach.map Subtype.val = q
    simpa using (List.attach_map_val (l := q) (f := id))
  calc
    anchoredTreeLength S ≤ firstTreeRouteCost (r.map Subtype.val) :=
      firstTreeAnchoredLength_le_route S hS r hr
    _ = firstTreeRouteCost q := congrArg firstTreeRouteCost hmap
    _ ≤ firstTreeRouteCost l := firstTreeRouteCost_sublist (List.filter_sublist)

end TiltedIsing.Impl.RG
