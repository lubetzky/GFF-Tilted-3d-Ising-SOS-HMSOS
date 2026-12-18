-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow

/-! # Translation of the original Wick cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Recenter the child address inside its original exterior summand. -/
theorem translateSourceWickAddresses_cons_perm
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool) (t : Pt)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (v : X.SourceWickIx Y j e n l x) :
    (X.translateSourceWickAddresses Y j unary t ⟨e.1 :: e.2, n, l, x⟩ v).1 = v.1 :=
  rfl

/-- Within one exterior summand, the complete field label moves by the
canonical Wick-label equivalence. -/
theorem translateFieldMarksFiber_label
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt) (p : Item5RemainderSlot)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (v : fieldMarksIx X Y j old new marked p) :
    (translateFieldMarksFiber X Y j t p ho hn hm v).1 =
      Item5FieldRootAddress.translateEquiv p.word t v.1 :=
  rfl

/-- The translated complete Wick field keeps the channel's arity and
the same cutoff membership. Only the actual assigned leaves change
their absolute queries. -/
theorem sourceWick_window_translate_iff (j : ℕ) (unary : Bool)
    (F : LatticeWindow) {e : SourceWord} {n : ℕ}
    (x : Fin n → Pt) (t : Pt) (a : Item5FieldRootAddress n e) :
    Item5FieldRootAddress.translateEquiv e t a ∈
      (Item5FieldRootAddress.window D j F (fun k => x k + t)).filter
        (fun i => decide (i.1.siblings = 0) = unary) ↔
    a ∈ (Item5FieldRootAddress.window D j F x).filter
        (fun i => decide (i.1.siblings = 0) = unary) := by
  constructor
  · intro ha
    obtain ⟨hmem, hcolor⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr
      ⟨(Item5FieldRootAddress.translateEquiv_mem_window D j F x t a).mp hmem, hcolor⟩
  · intro ha
    obtain ⟨hmem, hcolor⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr
      ⟨(Item5FieldRootAddress.translateEquiv_mem_window D j F x t a).mpr hmem, hcolor⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
