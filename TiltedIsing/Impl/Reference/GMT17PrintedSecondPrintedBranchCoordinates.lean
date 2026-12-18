-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedAnchorTerms
import Mathlib.Tactic

/-! # Choosing coordinates for a printed branching placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- A child shape together with its internal printed placement. -/
abbrev SecondPrintedChildDatum := Σ child : Unit ⊕ ShellTree 0, secondPrintedChildPositions child

/-- Recover an individual resolved choice's child datum before combining
it with the relative translations of the other children. -/
def secondCompletePrintedChildDatum (m : ℕ) (t : SecondCompleteChildIndex m) :
    SecondPrintedChildDatum :=
  ⟨secondCompletePrintedChild m t, secondCompletePrintedChildPosition m t⟩

/-- The child-placement product carried by a branching printed tree. -/
theorem secondPrintedBranchPositions_eq {n : ℕ} (c : Fin (n + 2) → Unit ⊕ ShellTree 0) :
    ShellTree.Positions 1 (.inr ⟨n, c⟩) =
      ChildPositions (fun i => secondPrintedChildPositions (c i)) := by
  rw [ShellTree.Positions]
  apply congrArg ChildPositions
  funext i
  generalize c i = b
  cases b <;> rfl

/-- Combine the joint relative translations and the fixed internal
placements into the branching parent placement of (6.64). -/
def secondPrintedBranchPlacement {n : ℕ} (x : Fin (n + 1) → Position)
    (child : Fin (n + 2) → SecondPrintedChildDatum) : SecondPrintedParentPlacement (n + 1) :=
  let c := fun i => (child i).1
  let p : ChildPositions (fun i => secondPrintedChildPositions (c i)) :=
    ((child 0).2, fun i => (x i, (child i.succ).2))
  ⟨⟨.inr ⟨n, c⟩, rfl⟩, cast (secondPrintedBranchPositions_eq c).symm p⟩

/-- Read the original relative translations and the children of a
positive-order printed parent. -/
def secondPrintedBranchCoordinates {n : ℕ} (p : SecondPrintedParentPlacement (n + 1)) :
    (Fin (n + 1) → Position) × (Fin (n + 2) → SecondPrintedChildDatum) := by
  obtain ⟨⟨τ, h⟩, p⟩ := p
  rcases τ with τ | ⟨m, child⟩
  · have : 0 = n + 1 := h
    exact (Nat.noConfusion this)
  · have hm : m + 1 = n + 1 := h
    have hmn : m = n := Nat.succ.inj hm
    subst m
    let P := cast (secondPrintedBranchPositions_eq child) p
    exact (fun i => (P.2 i).1, Fin.cases ⟨child 0, P.1⟩
      (fun i => ⟨child i.succ, (P.2 i).2⟩))

/-- Original-anchor coordinates are a left inverse for construction
of each branching placement. -/
theorem secondPrintedBranchCoordinates_placement {n : ℕ}
    (x : Fin (n + 1) → Position) (child : Fin (n + 2) → SecondPrintedChildDatum) :
    secondPrintedBranchCoordinates (secondPrintedBranchPlacement x child) = (x, child) := by
  let c := fun i => (child i).1
  let p : ChildPositions (fun i => secondPrintedChildPositions (c i)) :=
    ((child 0).2, fun i => (x i, (child i.succ).2))
  let P := cast (secondPrintedBranchPositions_eq c) (cast (secondPrintedBranchPositions_eq c).symm p)
  let F (Q : ChildPositions (fun i => secondPrintedChildPositions (c i))) :
      (Fin (n + 1) → Position) × (Fin (n + 2) → SecondPrintedChildDatum) :=
    (fun i => (Q.2 i).1, Fin.cases ⟨c 0, Q.1⟩ (fun i => ⟨c i.succ, (Q.2 i).2⟩))
  change F P = _
  have hP : P = p := by simp only [P, cast_cast, cast_eq]
  rw [hP]
  apply Prod.ext
  · rfl
  · funext i
    change Fin.cases (motive := fun _ => SecondPrintedChildDatum) ⟨c 0, p.1⟩
      (fun j => ⟨c j.succ, (p.2 j).2⟩) i = child i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cases_zero]
    · rw [Fin.cases_succ]

end TiltedIsing.Impl.Reference.GMT17Printed
