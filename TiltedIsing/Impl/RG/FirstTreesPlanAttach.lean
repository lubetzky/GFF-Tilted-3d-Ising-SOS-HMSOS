-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesDoubleTraversal
import Mathlib.Tactic

/-! # Attaching a subtree at an arbitrary occurrence

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Contraction and convolution legs attach at the actual
occurrence, which need not be the current traversal root.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Attach a child tree to a specified occurrence in the parent tree,
preserving the parent's root. A membership theorem supplies the exact
edge-cost formula. -/
@[expose] noncomputable def FirstTreeTraversalPlan.attach
    (p : FirstTreeTraversalPlan) (x : FieldOccurrence) (q : FirstTreeTraversalPlan) :
    FirstTreeTraversalPlan :=
  match p with
  | .point y => .join (.point y) q
  | .join p r => if x ∈ p.support then .join (p.attach x q) r
      else .join p (r.attach x q)

theorem FirstTreeTraversalPlan.attach_root (p : FirstTreeTraversalPlan)
    (x : FieldOccurrence) (q : FirstTreeTraversalPlan) : (p.attach x q).root = p.root := by
  induction p with
  | point y => rfl
  | join p r ihp ihr =>
    simp only [attach]
    split_ifs <;> simp [root,ihp]

theorem FirstTreeTraversalPlan.attach_support (p : FirstTreeTraversalPlan)
    (x : FieldOccurrence) (q : FirstTreeTraversalPlan) :
    (p.attach x q).support = p.support ∪ q.support := by
  induction p with
  | point y => rfl
  | join p r ihp ihr =>
    simp only [attach]
    split_ifs <;> simp only [support,ihp,ihr]
    all_goals ext y; simp only [Finset.mem_union]; tauto

/-- The sole additional cost is the actual joining edge, with no path
from the current root to the attachment occurrence charged again. -/
theorem FirstTreeTraversalPlan.attach_cost (p : FirstTreeTraversalPlan)
    (x : FieldOccurrence) (q : FirstTreeTraversalPlan) (hx : x ∈ p.support) :
    (p.attach x q).cost = p.cost + q.cost + occurrenceEdgeCost x q.root := by
  induction p with
  | point y =>
    have hxy : x = y := by simpa [support] using hx
    subst x
    rfl
  | join p r ihp ihr =>
    simp only [attach]
    split_ifs with hp
    · simp only [cost,ihp hp,attach_root]
      ring
    · have hr : x ∈ r.support := (Finset.mem_union.mp hx).resolve_left hp
      simp only [cost,ihr hr,attach_root]
      ring

end TiltedIsing.Impl.RG
