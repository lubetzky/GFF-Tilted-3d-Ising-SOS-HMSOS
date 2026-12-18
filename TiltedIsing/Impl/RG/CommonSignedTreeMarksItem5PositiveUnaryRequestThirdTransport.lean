-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestTransport

/-! # Transport the inherited occurrence through the unary request list -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest

private theorem unaryInheritedRequests_get_marked (s : Item5RemainderSlot) (z : ℂ) :
    (unaryInheritedRequests s z).get 2 = .markedRemainder s z := by
  let a : Item5ChildRequest := .markedRemainder s z
  show ([.localTerm 0, .oldRemainder s 0, a] : List Item5ChildRequest).get (Fin.succ (Fin.succ 0)) = a
  rw [List.get_cons_succ', List.get_cons_succ', List.get_cons_zero]

private theorem finCongr_apply_three_third (h : (3 : ℕ) = 3) :
    finCongr h (2 : Fin 3) = 2 :=
  Fin.ext (show (2 : ℕ) = 2 from Eq.refl 2)

/-- The inherited unary request keeps its third position and transports its
recursive index at the original predecessor slot. -/
theorem translateUnaryInheritedMarkedIndex
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    {t : Pt} (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (s : Item5RemainderSlot) (z z' : ℂ)
    (h : List.Forall₂ (Translated t) (unaryInheritedRequests s z)
      (unaryInheritedRequests (s.translateSources t) z'))
    (i : (marked s).Ix) :
    translateAddressList ho hn hm none none h (unaryInheritedMarkedIndex old new marked s z i) =
      unaryInheritedMarkedIndex old new marked (s.translateSources t) z' (hm s i) := by
  have hk := finCongr_apply_three_third h.length_eq
  have h₀ := unaryInheritedRequests_get_marked s z
  have h₁ : (unaryInheritedRequests (s.translateSources t) z').get
        (finCongr h.length_eq 2) = .markedRemainder (s.translateSources t) z' :=
    (congrArg (unaryInheritedRequests (s.translateSources t) z').get hk).trans
      (unaryInheritedRequests_get_marked (s.translateSources t) z')
  exact translateAddressList_marked_apply ho hn hm h 2 s z z' h₀ h₁ i

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
