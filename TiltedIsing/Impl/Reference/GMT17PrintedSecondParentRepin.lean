-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPlacements
import Mathlib.Tactic

/-! # Changing the anchor of each child at the second parent

The first endpoint of each printed child gives its original translation
in (6.64). Resolving a child's ordered slots can move that anchor to its
first point field, including when the local stencil moves the second field.
The shift depends on the resolved child data.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- After moving each child's anchor by (x_i), subtract the first child's
offset from all placements so it still defines the common origin. -/
def secondParentChildShift {s : ℕ} (x : Fin (s + 1) → Position) :
    (Fin s → Position) ≃ (Fin s → Position) where
  toFun t i := t i + (x i.succ - x 0)
  invFun t i := t i - (x i.succ - x 0)
  left_inv t := funext fun i => add_sub_cancel_right _ _
  right_inv t := funext fun i => sub_add_cancel _ _

private theorem secondParentChildShift_apply_anchor {s : ℕ}
    (x : Fin (s + 1) → Position) (t : Fin s → Position) (i : Fin (s + 1)) :
    Fin.cases 0 (secondParentChildShift x t) i =
      Fin.cases 0 t i + x i - x 0 := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    change t i + (x i.succ - x 0) = t i + x i.succ - x 0
    abel

/-- Shift each word to its relative child position before anchoring the
parent at its first retained field. -/
def secondParentPlacedLegs {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (u : PlaneSlot degree → Leg) (t : Fin s → Position) : PlaneSlot degree → Leg :=
  fun b => ((u b).1 + Fin.cases 0 t b.1, (u b).2)

/-- Changing each child's anchor and reindexing its translation preserves
the whole ordered parent datum at the first retained field. This includes
the internal positions of the connected Pfaffian. -/
theorem secondParentRootedLegs_eq_of_childShift {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (u : PlaneSlot degree → Leg) (t : Fin s → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (x : Fin (s + 1) → Position) :
    let v (b : PlaneSlot degree) : Leg := ((u b).1 - x b.1, (u b).2)
    parentRootedLegs (secondParentPlacedLegs u t) e =
      parentRootedLegs (secondParentPlacedLegs v (secondParentChildShift x t)) e := by
  intro v
  funext b
  apply Prod.ext
  · simp only [parentRootedLegs, secondParentPlacedLegs, v, secondParentChildShift_apply_anchor]
    abel
  · rfl

/-- The reindexing of the parent positions commutes with the signed placement
series for each tuple of resolved child words and local projections. The
equivalence allows the child offsets to depend on the whole tuple. -/
theorem secondParentPlacement_hasSum_iff_childShift {ι : Type*} {s d : ℕ}
    (degree : ι → Fin (s + 1) → ℕ) (u : ∀ i, PlaneSlot (degree i) → Leg)
    (e : ∀ i, Fin (2 * (d + 1)) ↪ PlaneSlot (degree i))
    (x : ι → Fin (s + 1) → Position)
    (F : ∀ i, (PlaneSlot (degree i) → Leg) → ℂ) (v : ℂ) :
    let p (i : ι) (b : PlaneSlot (degree i)) : Leg := ((u i b).1 - x i b.1, (u i b).2)
    HasSum (fun it : ι × (Fin s → Position) =>
      F it.1 (parentRootedLegs (secondParentPlacedLegs (u it.1) it.2) (e it.1))) v ↔
    HasSum (fun it : ι × (Fin s → Position) =>
      F it.1 (parentRootedLegs (secondParentPlacedLegs (p it.1) it.2) (e it.1))) v := by
  intro p
  let E : (ι × (Fin s → Position)) ≃ (ι × (Fin s → Position)) := {
    toFun it := (it.1, secondParentChildShift (x it.1) it.2)
    invFun it := (it.1, (secondParentChildShift (x it.1)).symm it.2)
    left_inv it := Prod.ext rfl ((secondParentChildShift _).symm_apply_apply _)
    right_inv it := Prod.ext rfl ((secondParentChildShift _).apply_symm_apply _) }
  let G (it : ι × (Fin s → Position)) :=
    F it.1 (parentRootedLegs (secondParentPlacedLegs (p it.1) it.2) (e it.1))
  have h : (fun it : ι × (Fin s → Position) =>
      F it.1 (parentRootedLegs (secondParentPlacedLegs (u it.1) it.2) (e it.1))) = G ∘ E := by
    funext it
    exact congrArg (F it.1) (secondParentRootedLegs_eq_of_childShift (u it.1) it.2 (e it.1) (x it.1))
  rw [h]
  exact E.hasSum_iff

end TiltedIsing.Impl.Reference.GMT17Printed
