-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalTransport

/-! # The recursive component of the translated marked Wick address -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The dependent child carrier at a fixed complete label. -/
abbrev fieldMarksChildIx (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (p : Item5RemainderSlot)
    (a : Item5FieldRootAddress p.degree p.word) :=
  (a.2.addressChildren (D := D) (j := j) (fun i => X.history i.val) (fun i => Y.history i.val)
    (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
    (fun i => p.legs (Fin.cast a.1.external_eq i))
    (fun i => p.positions (Fin.cast a.1.external_eq i)) old new marked).Ix

private theorem sigmaChildProjection {A B : Type} {I : A → Type} {J : B → Type}
    (e : A ≃ B) (f : ∀ a, I a ≃ J (e a)) (a : A) (b : I a) :
    @HEq _ (Equiv.sigmaCongr e f ⟨a, b⟩).2
      _ (f a b) :=
  HEq.rfl

/-- Translating the complete label and child pair transports its second
component by the original `translateChildAddresses` equivalence. -/
theorem translateFieldMarksFiber_child_heq_at_mk
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt) (p : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    (a : Item5FieldRootAddress p.degree p.word)
    (i : fieldMarksChildIx X Y j old new marked p a) :
    @HEq _ (translateFieldMarksFiber X Y j t p ho hn hm ⟨a, i⟩).2 _
      (a.2.translateChildAddresses (D := D) (j := j) t
        (fun k => X.history k.val) (fun k => Y.history k.val)
        (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
        (fun k => p.legs (Fin.cast a.1.external_eq k))
        (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm i) := by
  unfold translateFieldMarksFiber
  exact @sigmaChildProjection _ _ _ _ _ _ a i

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
