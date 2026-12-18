-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickTranslatedMass

/-! # Evaluate the restored Wick mass on the translated recursive child -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem occurrenceMass_at_label_eq_of_heq {I : Type} (C : I → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {i k : I} (hik : i = k) (a : (C i).Ix) (b : (C k).Ix) (hab : HEq a b) :
    trimOccurrenceMass (C i) F w W a = trimOccurrenceMass (C k) F w W b := by
  subst k
  rw [eq_of_heq hab]

/-- At a complete marked label, reading the child of the restored Wick
address is the same as applying the original child equivalence and reading
the resulting child. Both sides use the same cutoff and segment weights. -/
theorem translateFieldMarksFiber_childMass_at_mk
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt) (p : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    (a : Item5FieldRootAddress p.degree p.word)
    (v : fieldMarksChildIx X Y j old new marked p a)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let C := fieldMarksChildren X Y j old new marked (p.translateSources t)
    let u := translateFieldMarksFiber X Y j t p ho hn hm ⟨a, v⟩
    let a' := Item5FieldRootAddress.translateEquiv p.word t a
    let v' := a.2.translateChildAddresses (D := D) (j := j) t
      (fun k => X.history k.val) (fun k => Y.history k.val)
      (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
      (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm v
    trimOccurrenceMass (C u.1) F w W u.2 = trimOccurrenceMass (C a') F w W v' := by
  intro C u a' v'
  have hLabel : u.1 = a' := translateFieldMarksFiber_label X Y j t p ho hn hm ⟨a, v⟩
  have hChild : HEq u.2 v' := translateFieldMarksFiber_child_heq_at_mk X Y j t p ho hn hm a v
  exact occurrenceMass_at_label_eq_of_heq C F w W hLabel u.2 v' hChild

private theorem labelProperty_iff_of_heq {P : Type} {I : P → Type} {J : (p : P) → I p → Type}
    (M : (p : P) → I p → Prop) {p q : P} (hp : p = q)
    (a : Σ i : I p, J p i) (b : Σ i : I q, J q i) (h : HEq a b) :
    M p a.1 ↔ M q b.1 := by
  subst q
  rw [eq_of_heq h]

/-- The original complete-label gate stays on the same lattice cutoff
when the exterior probe of a positive source word is restored. -/
theorem translateSourceWickAddresses_window_iff
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool) (t : Pt) (s : Item5RemainderSlot)
    (hs : s.word ≠ []) (π : Equiv.Perm (Fin s.degree))
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (s.exteriorProbe D π).slot) (F : LatticeWindow) :
    let p := (s.exteriorProbe D π).slot
    let u := X.translateSourceWickAddresses Y j unary t s ⟨π, v⟩
    let p' := ((s.translateSources t).exteriorProbe D u.1).slot
    let M (q : Item5RemainderSlot) (a : Item5FieldRootAddress q.degree q.word) :=
      a ∈ (Item5FieldRootAddress.window D j F q.positions).filter
        (fun i => decide (i.1.siblings = 0) = unary)
    M p' u.2.1 ↔ M p v.1 := by
  intro p u p' M
  let ho := X.translateRemainder t j
  let hn := Y.translateRemainder t j
  let hm := X.translateRemainderChange Y t j
  let b := translateFieldMarksFiber X Y j t p ho hn hm v
  have hp : u.1 = π := rfl
  have hslot : p' = p.translateSources t :=
    (congrArg (fun k => ((s.translateSources t).exteriorProbe D k).slot) hp).trans
      (s.exteriorProbe_slot_translate_pos D hs t π)
  have hChild := translateFieldMarks_exterior_heq_at_mk X Y j t s hs ho hn hm π v
  let I (q : Item5RemainderSlot) := Item5FieldRootAddress q.degree q.word
  let J (q : Item5RemainderSlot) (a : I q) :=
    fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) q a
  refine (@labelProperty_iff_of_heq _ I J M _ _ hslot u.2 b hChild).trans ?_
  have hLabel : b.1 = Item5FieldRootAddress.translateEquiv p.word t v.1 :=
    translateFieldMarksFiber_label X Y j t p ho hn hm v
  rw [hLabel]
  exact sourceWick_window_translate_iff j unary F p.positions t v.1

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
