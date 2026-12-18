-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourAverage
import Mathlib.Tactic

/-! # Relative anchor coordinates for the ordered contours

The relative coordinates always measure from vertex zero. The common
translation then puts the first selected occurrence at the origin.
For one vertex there are no relative coordinates, and for two there
is one free lattice displacement.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Ordered contour word in relative displacement coordinates, pinned
at the selected first occurrence. -/
def planeTopRelativePositions {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree)
    (t : Fin s → Position) (b : PlaneSlot degree) : Position :=
  Fin.cases 0 t b.1 + offset b - (Fin.cases 0 t root.1 + offset root)

/-- Rooted ordered contour placements have independent relative
vertex positions measured from vertex zero. -/
def planeTopRelativePlacementEquiv {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree) :
    (Fin s → Position) ≃
      {x : PlaneSlot degree → Position //
        x root = 0 ∧ ∃ a : Fin (s + 1) → Position, ∀ b, x b = a b.1 + offset b} where
  toFun t := ⟨planeTopRelativePositions offset root t,
    sub_self _, ⟨fun i => Fin.cases 0 t i - (Fin.cases 0 t root.1 + offset root),
      fun b => by
        unfold planeTopRelativePositions
        exact add_sub_right_comm _ _ _⟩⟩
  invFun x i := (x.val ⟨i.succ, 0⟩ - offset ⟨i.succ, 0⟩) -
    (x.val ⟨0, 0⟩ - offset ⟨0, 0⟩)
  left_inv t := by
    funext i
    change (planeTopRelativePositions offset root t ⟨i.succ, 0⟩ - offset ⟨i.succ, 0⟩) -
      (planeTopRelativePositions offset root t ⟨0, 0⟩ - offset ⟨0, 0⟩) = t i
    simp only [planeTopRelativePositions, Fin.cases_succ, Fin.cases_zero]
    abel
  right_inv x := by
    rcases x.property with ⟨hx, a, ha⟩
    let t (i : Fin s) := (x.val ⟨i.succ, 0⟩ - offset ⟨i.succ, 0⟩) -
      (x.val ⟨0, 0⟩ - offset ⟨0, 0⟩)
    have ht (i : Fin (s + 1)) : Fin.cases 0 t i = a i - a 0 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [Fin.cases_succ]
        simp only [t, ha, add_sub_cancel_right]
    apply Subtype.ext
    funext b
    change planeTopRelativePositions offset root t b = x.val b
    unfold planeTopRelativePositions
    rw [ht, ht, ha b]
    have hroot : a root.1 + offset root = 0 := (ha root).symm.trans hx
    calc
      _ = a b.1 + offset b - (a root.1 + offset root) := by abel
      _ = _ := by rw [hroot, sub_zero]

/-- After selecting the external embedding, the supported rooted
words have exactly one color choice per complete slot and one
relative lattice coordinate per vertex after vertex zero. -/
def planeTopRelativeContourEquiv {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) :
    ((Fin (2 * (m + 1)) ↪ PlaneSlot degree) ×
      ((PlaneSlot degree → Fin 4) × (Fin s → Position))) ≃
      {q : PlaneTopContourDatum degree m //
        (planeTopContourOutput q 0).1 = 0 ∧
          ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset b} where
  toFun u :=
    let x := planeTopRelativePlacementEquiv offset (u.1 0) u.2.2
    ⟨⟨fun b => (x.val b, u.2.1 b), u.1⟩, x.property⟩
  invFun q :=
    let x := (⟨fun b => (q.val.1 b).1, q.property⟩ :
      {x : PlaneSlot degree → Position //
        x (q.val.2 0) = 0 ∧ ∃ a : Fin (s + 1) → Position, ∀ b, x b = a b.1 + offset b})
    ⟨q.val.2, fun b => (q.val.1 b).2, (planeTopRelativePlacementEquiv offset (q.val.2 0)).symm x⟩
  left_inv := by
    rintro ⟨e, color, t⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (planeTopRelativePlacementEquiv offset (e 0)).symm_apply_apply t
  right_inv q := by
    let E := planeTopRelativePlacementEquiv offset (q.val.2 0)
    let x := (⟨fun b => (q.val.1 b).1, q.property⟩ :
      {x : PlaneSlot degree → Position //
        x (q.val.2 0) = 0 ∧ ∃ a : Fin (s + 1) → Position, ∀ b, x b = a b.1 + offset b})
    apply Subtype.ext
    refine Prod.ext (funext fun b => Prod.ext ?_ rfl) rfl
    exact congrArg (fun u => u.val b) (E.apply_symm_apply x)

/-- The common root pin cancels on every displacement. -/
theorem planeTopRelativePositions_sub {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (root : PlaneSlot degree)
    (t : Fin s → Position) (a b : PlaneSlot degree) :
    planeTopRelativePositions offset root t a - planeTopRelativePositions offset root t b =
      (Fin.cases 0 t a.1 + offset a) - (Fin.cases 0 t b.1 + offset b) := by
  unfold planeTopRelativePositions
  abel

end TiltedIsing.Impl.Reference.GMT17Native
