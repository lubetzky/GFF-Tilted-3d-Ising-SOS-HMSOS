-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren

import Mathlib.Tactic

/-! # Empty allocations are independent of the source tables -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_subword_nil {r : ℕ} (owner : Fin ([] : SourceWord).length → Fin r)
    (i : Fin r) : subword [] owner i = [] := by
  simp [subword]

private theorem Item5CenteredState.component_nil_eq {D : KernelChart} {j : ℕ}
    (V : Item5CenteredState D) (H : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (c : Item5InputComponent) :
    V.component H Γ [] c = V.component H Γ' [] c := by
  cases c <;> rfl

namespace Item5ChildRequest

private def hasEmptySlot : Item5ChildRequest → Prop
  | .localTerm _ => True
  | .oldRemainder s _ | .newRemainder s _ | .markedRemainder s _ => s.word = []

private theorem addressList_eq_of_emptySlots
    (A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily)
    (hA : ∀ p, p.word = [] → A p = A' p)
    (hB : ∀ p, p.word = [] → B p = B' p)
    (hC : ∀ p, p.word = [] → C p = C' p)
    (site : Option ℕ) (requests : List Item5ChildRequest)
    (hreq : ∀ v ∈ requests, v.hasEmptySlot) :
    addressList A B C site requests = addressList A' B' C' site requests := by
  unfold addressList
  congr 1
  funext i
  have hi := hreq (requests.get i) (List.get_mem _ _)
  generalize requests.get i = request at hi ⊢
  cases request with
  | localTerm z => cases site <;> rfl
  | oldRemainder s z => simp only [addressFamily, hA s hi]
  | newRemainder s z => simp only [addressFamily, hB s hi]
  | markedRemainder s z => simp only [addressFamily, hC s hi]

end Item5ChildRequest

section

variable {D : KernelChart} {j r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

private theorem Item5CenteredUnmarkedAddress.childRequests_nil
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    addr.childRequests (D := D) H Γ mask l x i =
      addr.childRequests (D := D) H Γ' mask l x i := by
  simp only [childRequests, childSlot, Item5CenteredState.childPart,
    item5_subword_nil, Item5CenteredState.component_nil_eq _ _ Γ Γ']

private theorem Item5CenteredAddress.childRequests_nil
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (Γ Δ Γ' Δ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    addr.childRequests (D := D) H H' Γ Δ mask l x i =
      addr.childRequests (D := D) H H' Γ' Δ' mask l x i := by
  simp only [childRequests, childSlot, Item5CenteredState.childPart, item5_subword_nil,
    Item5CenteredState.component_nil_eq _ _ Γ Γ',
    Item5CenteredState.component_nil_eq _ _ Δ Δ']

/-- On an empty source word every unchanged request reads only an
empty allocated child. The full signed Wick coefficient and the
recursive occurrence family are independent of the prescribed source table. -/
theorem Item5CenteredUnmarkedAddress.addressChildren_nil_congr
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (A A' : Item5RemainderSlot → Item5AddressFamily)
    (hA : ∀ p, p.word = [] → A p = A' p) :
    addr.addressChildren (D := D) H Γ mask g l x A =
      addr.addressChildren (D := D) H Γ' mask g l x A' := by
  have hW : addr.wickFactor (D := D) H Γ mask g l x = addr.wickFactor (D := D) H Γ' mask g l x := by
    simp only [wickFactor, item5_subword_nil, Item5CenteredState.component_nil_eq _ _ Γ Γ']
  simp only [addressChildren, hW, addr.childRequests_nil H Γ Γ' mask l x]
  congr 3
  funext i
  apply Item5ChildRequest.addressList_eq_of_emptySlots _ _ _ _ _ _ hA
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro request hreq
  simp only [childRequests, List.mem_cons, List.not_mem_nil, or_false] at hreq
  rcases hreq with rfl | rfl
  · trivial
  · change (addr.childSlot l x i).word = []
    exact item5_subword_nil addr.1 i

/-- The same empty-word independence holds for every selected
chronological occurrence, including a changed tree line or cofactor. -/
theorem Item5CenteredAddress.addressChildren_nil_congr
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (Γ Δ Γ' Δ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily)
    (hA : ∀ p, p.word = [] → A p = A' p)
    (hB : ∀ p, p.word = [] → B p = B' p)
    (hC : ∀ p, p.word = [] → C p = C' p) :
    addr.addressChildren (D := D) H H' Γ Δ mask g g' l x A B C =
      addr.addressChildren (D := D) H H' Γ' Δ' mask g g' l x A' B' C' := by
  have hW : addr.wickFactor (D := D) H H' Γ Δ mask g g' l x =
      addr.wickFactor (D := D) H H' Γ' Δ' mask g g' l x := by
    simp only [wickFactor, item5_subword_nil, Item5CenteredState.component_nil_eq _ _ Γ Γ',
      Item5CenteredState.component_nil_eq _ _ Δ Δ']
  simp only [addressChildren, hW, addr.childRequests_nil H H' Γ Δ Γ' Δ' mask l x]
  congr 3
  funext i
  apply Item5ChildRequest.addressList_eq_of_emptySlots _ _ _ _ _ _ hA hB hC
  have hs : (addr.childSlot l x i).word = [] := item5_subword_nil addr.1 i
  unfold childRequests
  split <;> dsimp only <;> (try split_ifs) <;> simp [Item5ChildRequest.hasEmptySlot, hs]

end

end TiltedIsing.Impl.RG.Packet3
