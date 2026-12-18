-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickChildMass

/-! # The original exterior average of a canonical forward unary column -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5CenteredAddress Item5RemainderSlot

private theorem Item5RemainderSlot.exteriorProbe_slot_eq_of_word_ne_nil
    (D : KernelChart) (p : Item5RemainderSlot) (h : p.word ≠ [])
    (π : Equiv.Perm (Fin p.degree)) :
    (p.exteriorProbe D π).slot = ⟨p.word, p.degree, p.legs ∘ π, p.positions ∘ π⟩ := by
  rcases p with ⟨e, n, l, x⟩
  cases e with
  | nil => exact (h rfl).elim
  | cons f es => rfl

namespace Item5RelativeSourceSlot

/-- On a positive word the original exterior probe permutes the
relative legs and positions and keeps the complete ordered word. -/
theorem exteriorProbe_atAnchor_zero_slot (D : KernelChart) {m : ℕ}
    (r : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (r.1 + 2))) :
    ((r.atAnchor 0).exteriorProbe D π).slot =
      ⟨(r.atAnchor 0).word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩ := by
  have hn : (r.atAnchor 0).word ≠ [] := by
    rw [r.atAnchor_zero]
    exact List.cons_ne_nil _ _
  refine (Item5RemainderSlot.exteriorProbe_slot_eq_of_word_ne_nil D (r.atAnchor 0) hn π).trans ?_
  change (⟨(r.atAnchor 0).word, r.1 + 2, r.2.2 ∘ π, (r.atAnchor 0).positions ∘ π⟩ :
    Item5RemainderSlot) = _
  have positions_heq {s t : Item5RemainderSlot} (h : s = t) : HEq s.positions t.positions := by
    subst t
    rfl
  have hx : (r.atAnchor 0).positions = r.2.1.1 :=
    eq_of_heq (positions_heq r.atAnchor_zero)
  exact congrArg (fun x => (⟨(r.atAnchor 0).word, r.1 + 2, r.2.2 ∘ π, x ∘ π⟩ :
    Item5RemainderSlot)) hx

end Item5RelativeSourceSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Changing the description of the exterior slot transports its
complete Wick occurrence and leaves the restored scalar probe mass intact. -/
theorem sourceWickProbeMass_translate_eq_of_slot
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (u : Pt) {p q : Item5RemainderSlot} (hp : p = q)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) q)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let v₀ := Equiv.cast (congrArg I hp.symm) v
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    X.sourceWickProbeMass Y F j true (p.translateSources u)
      (translateFieldMarksFiber X Y j u p ho hn hm v₀) w W =
    X.sourceWickProbeMass Y F j true (q.translateSources u)
      (translateFieldMarksFiber X Y j u q ho hn hm v) w W := by
  subst q
  rfl

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
