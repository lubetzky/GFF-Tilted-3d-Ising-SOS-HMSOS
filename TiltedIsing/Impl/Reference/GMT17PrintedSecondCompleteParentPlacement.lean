-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRepin
import Mathlib.Tactic

/-! # Reindexing resolved input positions at a fixed parent selection -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Every resolved source is retained alongside the absolute position
of its first field in the rooted Wick datum. -/
abbrev SecondPlacedChildTuple {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
  {A : (PlaneSlot degree → Leg) × (∀ i, SecondCompleteChildIndex (degree i) × Position) //
    (A.1 (e 0)).1 = 0 ∧ ∀ i j,
      translateResolvedWord (secondCompleteChildWord (degree i) (A.2 i).1) (A.2 i).2 j =
        A.1 ⟨i, j⟩}

/-- Change from the printed relative positions of the prepared children
to the rooted positions of the parent Wick datum. This retains the same
child choice at each insertion and the same ordered external selection. -/
def secondCompleteParentPlacementEquiv {s d : ℕ} (degree : Fin (s + 1) → ℕ)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    ((Fin s → Position) × (∀ i, SecondCompleteChildIndex (degree i))) ≃
      SecondPlacedChildTuple e where
  toFun A := by
    let u (b : PlaneSlot degree) := secondCompleteChildWord (degree b.1) (A.2 b.1) b.2
    let v := secondParentPlacedLegs u A.1
    let y := (v (e 0)).1
    refine ⟨(parentRootedLegs v e, fun i => (A.2 i, Fin.cases 0 A.1 i - y)), sub_self _, ?_⟩
    intro i j
    refine Prod.ext ?_ rfl
    change (u ⟨i, j⟩).1 + (Fin.cases 0 A.1 i - y) =
      (u ⟨i, j⟩).1 + Fin.cases 0 A.1 i - y
    abel
  invFun A := (fun i => (A.val.2 i.succ).2 - (A.val.2 0).2, fun i => (A.val.2 i).1)
  left_inv A := by
    refine Prod.ext ?_ rfl
    funext i
    let u (b : PlaneSlot degree) := secondCompleteChildWord (degree b.1) (A.2 b.1) b.2
    let y := (secondParentPlacedLegs u A.1 (e 0)).1
    change (Fin.cases 0 A.1 i.succ - y) - (Fin.cases 0 A.1 0 - y) = A.1 i
    rw [Fin.cases_succ, Fin.cases_zero]
    abel
  right_inv A := by
    let x (i : Fin (s + 1)) := (A.val.2 i).2
    let j : Fin s → Position := fun i => x i.succ - x 0
    let u (b : PlaneSlot degree) := secondCompleteChildWord (degree b.1) (A.val.2 b.1).1 b.2
    let v := secondParentPlacedLegs u j
    have hx (i : Fin (s + 1)) : Fin.cases 0 j i = x i - x 0 := by
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (sub_self _).symm
    have hv (b : PlaneSlot degree) : (v b).1 = (A.val.1 b).1 - x 0 := by
      have h := congrArg (fun g : Leg => g.1) (A.property.2 b.1 b.2)
      change (u b).1 + x b.1 = (A.val.1 b).1 at h
      change (u b).1 + Fin.cases 0 j b.1 = _
      rw [hx, ← h]
      abel
    have hy : (v (e 0)).1 = -x 0 := by rw [hv, A.property.1, zero_sub]
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change parentRootedLegs v e = A.val.1
      funext b
      refine Prod.ext ?_ ?_
      · change (v b).1 - (v (e 0)).1 = (A.val.1 b).1
        rw [hy, hv]
        abel
      · have h := congrArg (fun g : Leg => g.2) (A.property.2 b.1 b.2)
        exact h
    · funext i
      refine Prod.ext rfl ?_
      change Fin.cases 0 j i - (v (e 0)).1 = x i
      rw [hx, hy]
      abel

end TiltedIsing.Impl.Reference.GMT17Printed
