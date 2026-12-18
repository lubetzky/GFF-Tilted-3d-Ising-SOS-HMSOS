-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import Mathlib.Tactic

/-! # Shifting the root pivot and the child source pin -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Remove the common translation fixed by the pinned source. Parent
displacements can then be summed using the ordinary rooted coordinates. -/
def item5SourcePivotsZeroEquiv {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (y : Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    Item5SourcePivots owner y e ≃ {x : Fin r → Pt // x (owner 0) = 0} where
  toFun x := ⟨fun i => x.val i - (y - anchor (e 0)), by
    change x.val (owner 0) - (y - anchor (e 0)) = 0
    have h := congrArg (fun b : Pt => b - anchor (e 0)) x.property
    rw [add_sub_cancel_left] at h
    rw [h, sub_self]⟩
  invFun x := ⟨fun i => x.val i + (y - anchor (e 0)), by
    change anchor (e 0) + (x.val (owner 0) + (y - anchor (e 0))) = y
    rw [x.property, zero_add, add_sub_cancel]⟩
  left_inv x := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  right_inv x := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)

theorem item5SourcePivotsZeroEquiv_parentDifference {r m : ℕ}
    (owner : Fin (m + 1) → Fin r) (y : Pt) (e : Fin (m + 1) → CoefficientRgEdge)
    (x : Item5SourcePivots owner y e) (i j : Fin r) :
    ((item5SourcePivotsZeroEquiv owner y e) x).val i -
        ((item5SourcePivotsZeroEquiv owner y e) x).val j = x.val i - x.val j :=
  by
    change (x.val i - _) - (x.val j - _) = _
    exact sub_sub_sub_cancel_right _ _ _

/-- A sourced child can be summed with a source pin instead of a field
pivot. The source slot is arbitrary, so a fixed occurrence can be used
inside each allocation fibre. -/
def item5ChildSourcePivotEquiv {L : Type*} {n m : ℕ} (i : Fin n) (j : Fin (m + 1)) :
    ({z : Fin n → L × Pt // (z i).2 = 0} × (Fin (m + 1) → CoefficientRgEdge)) ≃
      ((Fin n → L × Pt) × {e : Fin (m + 1) → CoefficientRgEdge // anchor (e j) = 0}) where
  toFun u :=
    let r := anchor (u.2 j)
    (fun k => ((u.1.val k).1, (u.1.val k).2 - r),
      ⟨fun k => item5SourceAt (anchor (u.2 k) - r) (u.2 k).2, by
        rw [item5SourceAt_anchor, sub_self]⟩)
  invFun u :=
    let r := (u.1 i).2
    (⟨fun k => ((u.1 k).1, (u.1 k).2 - r), sub_self _⟩,
      fun k => item5SourceAt (anchor (u.2.val k) - r) (u.2.val k).2)
  left_inv u := by
    have hr : (u.1.val i).2 - anchor (u.2 j) = -anchor (u.2 j) := by
      rw [u.1.property, zero_sub]
    apply Prod.ext
    · apply Subtype.ext
      funext k
      refine Prod.ext rfl ?_
      change (u.1.val k).2 - anchor (u.2 j) - ((u.1.val i).2 - anchor (u.2 j)) = _
      rw [hr, sub_neg_eq_add, sub_add_cancel]
    · funext k
      change item5SourceAt (anchor (item5SourceAt (anchor (u.2 k) - anchor (u.2 j)) (u.2 k).2) -
        ((u.1.val i).2 - anchor (u.2 j))) (u.2 k).2 = u.2 k
      rw [item5SourceAt_anchor, hr, sub_neg_eq_add, sub_add_cancel, item5SourceAt_reconstruct]
  right_inv u := by
    have hr : anchor (item5SourceAt (anchor (u.2.val j) - (u.1 i).2) (u.2.val j).2) =
        -(u.1 i).2 := by
      rw [item5SourceAt_anchor, u.2.property, zero_sub]
    apply Prod.ext
    · funext k
      refine Prod.ext rfl ?_
      change (u.1 k).2 - (u.1 i).2 -
        anchor (item5SourceAt (anchor (u.2.val j) - (u.1 i).2) (u.2.val j).2) = _
      rw [hr, sub_neg_eq_add, sub_add_cancel]
    · apply Subtype.ext
      funext k
      change item5SourceAt
        (anchor (item5SourceAt (anchor (u.2.val k) - (u.1 i).2) (u.2.val k).2) -
          anchor (item5SourceAt (anchor (u.2.val j) - (u.1 i).2) (u.2.val j).2)) (u.2.val k).2 = _
      rw [hr, item5SourceAt_anchor, sub_neg_eq_add, sub_add_cancel, item5SourceAt_reconstruct]

end TiltedIsing.Impl.RG.Packet3
