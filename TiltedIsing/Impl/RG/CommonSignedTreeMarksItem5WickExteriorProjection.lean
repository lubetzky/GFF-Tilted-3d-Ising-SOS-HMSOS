-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # The exterior permutation component of the translated Wick address -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sigmaRightChildDite {A : Type} {I J K : A → Type}
    {P : Prop} [Decidable P] (left : P → ∀ a, I a ≃ J a)
    (move : ∀ a, I a ≃ K a) (align : ¬ P → ∀ a, K a = J a)
    (hn : ¬ P) (a : A) (b : I a) :
    @HEq _ (Equiv.sigmaCongrRight
      (fun a => if h : P then left h a else (move a).trans (Equiv.cast (align h a)))
      ⟨a, b⟩).2 _ (move a b) := by
  change @HEq (J a)
    ((if h : P then left h a else (move a).trans (Equiv.cast (align h a))) b)
    (K a) (move a b)
  rw [dite_eq_right hn, Equiv.trans_apply, Equiv.cast_apply]
  exact cast_heq _ _

/-- On a nonempty source word, the exterior transport preserves the
permutation and sends the child through the original Wick fiber,
followed by the equality identifying the translated exterior slot. -/
theorem translateFieldMarks_exterior_heq_at_mk
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt) (s : Item5RemainderSlot)
    (hs : s.word ≠ [])
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    (π : Equiv.Perm (Fin s.degree))
    (i : fieldMarksIx X Y j old new marked (s.exteriorProbe D π).slot) :
    @HEq _ (translateFieldMarks X Y j t ho hn hm s ⟨π, i⟩).2
      _ (translateFieldMarksFiber X Y j t (s.exteriorProbe D π).slot ho hn hm i) := by
  classical
  let F := fieldMarksIx X Y j old new marked
  let I (p : Equiv.Perm (Fin s.degree)) := F (s.exteriorProbe D p).slot
  let J (p : Equiv.Perm (Fin s.degree)) := F ((s.translateSources t).exteriorProbe D p).slot
  let K (p : Equiv.Perm (Fin s.degree)) := F ((s.exteriorProbe D p).slot.translateSources t)
  let left (h : s.word = []) (p : Equiv.Perm (Fin s.degree)) : I p ≃ J p :=
    Equiv.cast (congrArg F (s.exteriorProbe_slot_translate_empty D h t p).symm)
  let move (p : Equiv.Perm (Fin s.degree)) : I p ≃ K p :=
    translateFieldMarksFiber X Y j t (s.exteriorProbe D p).slot ho hn hm
  let align (h : s.word ≠ []) (p : Equiv.Perm (Fin s.degree)) : K p = J p :=
    congrArg F (s.exteriorProbe_slot_translate_pos D h t p).symm
  have hp := @sigmaRightChildDite _ I J K _ _ left move align hs π i
  unfold translateFieldMarks
  exact hp

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
