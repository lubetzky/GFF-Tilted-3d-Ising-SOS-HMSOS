-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAssignments
import Mathlib.Tactic

/-!
# Counting occurrence assignments by their actual vertex fibers
 The source domain can be the incidence
slots of a Wick tree; the target is the selected contracted occurrences.
The vertex constraint decomposes an injective assignment into the exact
local injections counted by the falling factorials.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An injective assignment that preserves the vertex of every slot. -/
abbrev JetKernelOneStepFiberAssignment {I A B : Type*}
    (source : A → I) (target : B → I) :=
  {f : A ↪ B // ∀ a, target (f a) = source a}

/-- Restrict an actual occurrence assignment to every vertex fiber. -/
@[expose] def jetKernelOneStepAssignmentFibers {I A B : Type*}
    (source : A → I) (target : B → I)
    (f : JetKernelOneStepFiberAssignment source target) (i : I) :
    {a : A // source a = i} ↪ {b : B // target b = i} where
  toFun a := ⟨f.val a.val, (f.property a.val).trans a.property⟩
  inj' := fun _ _ h => Subtype.ext (f.val.injective (congrArg Subtype.val h))

/-- Fiber restriction loses no information, including when several
physical labels or positions coincide. Occurrence indices remain distinct. -/
theorem jetKernelOneStep_assignment_fibers_injective {I A B : Type*}
    (source : A → I) (target : B → I) :
    Function.Injective (jetKernelOneStepAssignmentFibers source target) := by
  intro f g h
  apply Subtype.ext
  apply Function.Embedding.ext
  intro a
  exact congrArg (fun z => (z ⟨a, rfl⟩).val) (congrFun h (source a))

/-- `source` records the vertex of an incident line
slot and `target` the vertex of a contracted occurrence. All types are
finite. The left side counts the actual vertex-preserving injective
assignments. The right side is the product of local falling factorials;
no occurrence-capacity or already-contracted norm bound is assumed. -/
theorem jetKernelOneStep_fiber_assignments_card_bound
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (source : A → I) (target : B → I) :
    Nat.card (JetKernelOneStepFiberAssignment source target) ≤
      ∏ i, (Fintype.card {b : B // target b = i}).descFactorial
        (Fintype.card {a : A // source a = i}) := by
  have h := Nat.card_le_card_of_injective
    (jetKernelOneStepAssignmentFibers source target)
    (jetKernelOneStep_assignment_fibers_injective source target)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_embedding_eq] using h

end TiltedIsing.Impl.RG
