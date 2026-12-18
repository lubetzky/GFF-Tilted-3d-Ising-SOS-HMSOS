-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestThirdTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # Transport the third unary request inside the original Wick child product -/

public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5ChildRequest

private theorem translateUnaryIndex_of_list_eq
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {t : Pt}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t)
    {as bs : List Item5ChildRequest} (h : List.Forall₂ (Translated t) as bs)
    (s : Item5RemainderSlot) (z z' : ℂ)
    (ha : as = Item5CenteredAddress.unaryInheritedRequests s z)
    (hb : bs = Item5CenteredAddress.unaryInheritedRequests (s.translateSources t) z')
    (i : (marked s).Ix) :
    let F (r : List Item5ChildRequest) := (addressList old new marked none r).Ix
    translateAddressList ho hn hm none none h
      ((Equiv.cast (congrArg F ha)).symm
        (Item5CenteredAddress.unaryInheritedMarkedIndex old new marked s z i)) =
      (Equiv.cast (congrArg F hb)).symm
        (Item5CenteredAddress.unaryInheritedMarkedIndex old new marked (s.translateSources t) z' (hm s i)) := by
  subst as
  subst bs
  exact Item5CenteredAddress.translateUnaryInheritedMarkedIndex ho hn hm s z z' h i

end Item5ChildRequest

namespace Item5CenteredAddress

open Item5ChildRequest

/-- The marked entry in the sole child's ordered request list is
transported by the original Wick child equivalence. Its predecessor
is restored at the translated query, with the same request selector. -/
theorem translateChildAddresses_unary_marked_apply
    {D : KernelChart} {j q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e) (t : Pt) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (hmark : addr.2.2.2.2 = .inl 0)
    (s : Item5RemainderSlot) (z z' : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s z)
    (hb : ((translateWord t) addr).childRequests (D := D) H K Γ Γ' mask l (fun k => x k + t) 0 =
      unaryInheritedRequests (s.translateSources t) z')
    (v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix)
    (i : (marked s).Ix) :
    let F (r : List Item5ChildRequest) := (addressList old new marked none r).Ix
    HEq (v 0) ((Equiv.cast (congrArg F ha)).symm
      (unaryInheritedMarkedIndex old new marked s z i)) →
    HEq ((addr.translateChildAddresses (D := D) t H K Γ Γ' mask g g' l x ho hn hm v) 0)
      ((Equiv.cast (congrArg F hb)).symm
        (unaryInheritedMarkedIndex old new marked (s.translateSources t) z' (hm s i))) := by
  intro F hv
  let as := addr.childRequests (D := D) H K Γ Γ' mask l x 0
  let bs := ((translateWord t) addr).childRequests (D := D) H K Γ Γ' mask l (fun k => x k + t) 0
  let h : List.Forall₂ (Translated t) as bs := addr.childRequests_translateWord (D := D)
    t H K Γ Γ' mask l x 0
  let i₀ := (Equiv.cast (congrArg F ha)).symm (unaryInheritedMarkedIndex old new marked s z i)
  let i₁ := (Equiv.cast (congrArg F hb)).symm
    (unaryInheritedMarkedIndex old new marked (s.translateSources t) z' (hm s i))
  have transport {u w : Option ℕ} (hu : u = none) (hw : w = none)
      (a₀ : (addressList old new marked u as).Ix) (ha₀ : HEq a₀ i₀) :
      HEq (translateAddressList ho hn hm u w h a₀) i₁ := by
    subst u
    subst w
    have he := eq_of_heq ha₀
    rw [he]
    exact heq_of_eq (Item5ChildRequest.translateUnaryIndex_of_list_eq ho hn hm h s z z' ha hb i)
  unfold translateChildAddresses
  dsimp only
  refine transport ?_ ?_ (v 0) hv
  · simp only [hmark, decide_true, Bool.true_eq_false, and_false, ite_false]
  · have hmark' : ((translateWord t) addr).2.2.2.2 = .inl 0 := hmark
    simp only [hmark', decide_true, Bool.true_eq_false, and_false, ite_false]

end Item5CenteredAddress
end TiltedIsing.Impl.RG.Packet3
