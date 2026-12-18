-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRepin
import Mathlib.Tactic

/-! # Choosing a different fixed child anchor in a mixed fast parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Relative translations can fix any child of the ordered parent.
Changing that pin preserves the child order and is inverted by fixing
the former child again. -/
def secondParentAnchorEquiv {s : ℕ} (i j : Fin (s + 1)) :
    {x : Fin (s + 1) → Position // x i = 0} ≃ {x : Fin (s + 1) → Position // x j = 0} where
  toFun x := ⟨fun v => x.val v - x.val j, sub_self _⟩
  invFun x := ⟨fun v => x.val v - x.val i, sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    change (x.val v - x.val j) - (x.val i - x.val j) = x.val v
    rw [x.property]
    abel
  right_inv x := by
    apply Subtype.ext
    funext v
    change (x.val v - x.val i) - (x.val j - x.val i) = x.val v
    rw [x.property]
    abel

/-- The full rooted Wick positions do not depend on the child whose
relative translation is held at zero. In particular this change of
variables is valid when the mixed bilinear is the first child. -/
theorem parentRootedLegs_eq_of_newChildAnchor {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (i j : Fin (s + 1)) (u : PlaneSlot degree → Leg)
    (x : {x : Fin (s + 1) → Position // x i = 0})
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    parentRootedLegs (fun b => ((u b).1 + x.val b.1, (u b).2)) e =
      parentRootedLegs (fun b => ((u b).1 + (secondParentAnchorEquiv i j x).val b.1, (u b).2)) e := by
  funext b
  refine Prod.ext ?_ rfl
  change (u b).1 + x.val b.1 - ((u (e 0)).1 + x.val (e 0).1) =
    (u b).1 + (x.val b.1 - x.val j) - ((u (e 0)).1 + (x.val (e 0).1 - x.val j))
  abel

end TiltedIsing.Impl.Reference.GMT17Printed
