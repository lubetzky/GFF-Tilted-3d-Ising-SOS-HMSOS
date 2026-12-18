-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateRequests

/-! # Transport the original marked request through its list address -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5ChildRequest

variable {old new marked : Item5RemainderSlot → Item5AddressFamily}
variable {t : Pt}

/-- On a marked request, the canonical request translation is precisely
the inherited transport at the allocated coefficient query. -/
theorem translateAddress_marked_apply
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    (s : Item5RemainderSlot) (z z' : ℂ)
    (h : Translated t (.markedRemainder s z) (.markedRemainder (s.translateSources t) z'))
    (i : (marked s).Ix) :
    translateAddress ho hn hm none none h i = hm s i := by
  rfl

/-- Transporting a request list selects the same request index and on
its marked summand applies the predecessor's transport at that slot. -/
theorem translateAddressList_marked_apply
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    {as bs : List Item5ChildRequest} (h : List.Forall₂ (Translated t) as bs)
    (k : Fin as.length) (s : Item5RemainderSlot) (z z' : ℂ)
    (hOld : as.get k = .markedRemainder s z)
    (hNew : bs.get (finCongr h.length_eq k) = .markedRemainder (s.translateSources t) z')
    (i : (marked s).Ix) :
    let eOld := Equiv.cast (congrArg (fun r => (addressFamily old new marked none r).Ix) hOld)
    let eNew := Equiv.cast (congrArg (fun r => (addressFamily old new marked none r).Ix) hNew)
    translateAddressList ho hn hm none none h ⟨k, eOld.symm i⟩ =
      ⟨finCongr h.length_eq k, eNew.symm (hm s i)⟩ := by
  intro eOld eNew
  change (⟨finCongr h.length_eq k,
    translateAddress ho hn hm none none (h.get k.isLt (finCongr h.length_eq k).isLt) (eOld.symm i)⟩ :
    (addressList old new marked none bs).Ix) = _
  apply congrArg (Sigma.mk (finCongr h.length_eq k))
  let hStep := h.get k.isLt (finCongr h.length_eq k).isLt
  have hcongr {a b : Item5ChildRequest} (ha : a = .markedRemainder s z)
      (hb : b = .markedRemainder (s.translateSources t) z') (h' : Translated t a b) :
      let toA := Equiv.cast (congrArg (fun r => (addressFamily old new marked none r).Ix) ha)
      let toB := Equiv.cast (congrArg (fun r => (addressFamily old new marked none r).Ix) hb)
      translateAddress ho hn hm none none h' (toA.symm i) = toB.symm (hm s i) := by
    subst a
    subst b
    exact translateAddress_marked_apply ho hn hm s z z' h' i
  exact hcongr hOld hNew hStep

end TiltedIsing.Impl.RG.Packet3.Item5ChildRequest
