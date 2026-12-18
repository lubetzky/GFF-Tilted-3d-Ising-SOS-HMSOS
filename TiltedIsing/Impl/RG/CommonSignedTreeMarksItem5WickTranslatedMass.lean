-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickExteriorProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

/-! # The child mass of the restored positive Wick occurrence -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- The actual marked child family of a complete Wick label at its probe slot. -/
noncomputable abbrev fieldMarksChildren (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (p : Item5RemainderSlot)
    (a : Item5FieldRootAddress p.degree p.word) : Item5AddressFamily :=
  a.2.addressChildren (D := D) (j := j) (fun k => X.history k.val) (fun k => Y.history k.val)
    (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
    (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k)) old new marked

private theorem childMass_eq_of_heq {P : Type} {I : P → Type}
    (B : (p : P) → I p → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {p q : P} (hp : p = q)
    (v : Σ i : I p, (B p i).Ix) (u : Σ i : I q, (B q i).Ix) (h : HEq v u) :
    trimOccurrenceMass (B p v.1) F w W v.2 =
      trimOccurrenceMass (B q u.1) F w W u.2 := by
  subst q
  rw [eq_of_heq h]

/-- Restoring the positive Wick occurrence evaluates the same actual
child mass whether the exterior probe or the inner slot is translated
first. The complete label and its child travel together. -/
theorem translateSourceWickAddresses_childMass
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool) (t : Pt) (s : Item5RemainderSlot)
    (hs : s.word ≠ []) (π : Equiv.Perm (Fin s.degree))
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (s.exteriorProbe D π).slot)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let C := fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let a := X.translateSourceWickAddresses Y j unary t s ⟨π, v⟩
    let p := (s.exteriorProbe D π).slot
    let b := translateFieldMarksFiber X Y j t p (X.translateRemainder t j)
      (Y.translateRemainder t j) (X.translateRemainderChange Y t j) v
    trimOccurrenceMass (C ((s.translateSources t).exteriorProbe D a.1).slot a.2.1)
      F w W a.2.2 =
    trimOccurrenceMass (C (p.translateSources t) b.1) F w W b.2 := by
  intro C a p b
  have hp : a.1 = π := rfl
  let I (q : Item5RemainderSlot) := Item5FieldRootAddress q.degree q.word
  have hslot : ((s.translateSources t).exteriorProbe D a.1).slot = p.translateSources t :=
    (congrArg (fun k => ((s.translateSources t).exteriorProbe D k).slot) hp).trans
      (s.exteriorProbe_slot_translate_pos D hs t π)
  have h := translateFieldMarks_exterior_heq_at_mk X Y j t s hs (X.translateRemainder t j)
    (Y.translateRemainder t j) (X.translateRemainderChange Y t j) π v
  exact @childMass_eq_of_heq _ I C F w W _ _ hslot a.2 b h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
