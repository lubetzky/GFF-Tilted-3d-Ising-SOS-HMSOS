-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests

/-! # Actual recursive requests at a rooted marked branching label -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

open Item5CenteredAddress (unaryInheritedRequests)

private theorem remainderSlot_legs_heq {p q : Item5RemainderSlot} (h : p = q) :
    HEq p.legs q.legs := by
  subst q
  rfl

/-- The marked child reads the third request at its actual rooted slot.
An untouched sibling carries its local request and reads the side
selected by its position in the ordered product telescope. -/
theorem item5_rootedBranch_inheritedChildRequests {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let s := item5RootedBranchChildRequest a pivot owner u z x i
    let ζ := if c i = .regular ∧ mask i s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    let w := (Item5CenteredState.localState D).childPart H Γ s.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    v.childRequests (D := D) H H Γ Γ mask l y i =
      if i = k then unaryInheritedRequests s ζ
      else [.localTerm w, if i < k then .newRemainder s ζ else .oldRemainder s ζ] := by
  intro p v l y s ζ w
  have hs : v.childSlot l y i = s :=
    (item5BranchAddressAt_childSlot owner p h c (.inl k) i).trans
      (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i)
  let s₀ := v.childSlot l y i
  let ζ₀ := if c i = .regular ∧ mask i s₀.legs then (1 + KernelChart.z H)⁻¹ ^ (s₀.degree / 2) else 0
  let L := fun e => (Item5CenteredState.localState D).childPart H Γ e (c i) a mask i
    (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
  have hl : s₀.legs = s.legs := eq_of_heq (remainderSlot_legs_heq hs)
  have hζ : ζ₀ = ζ := by
    dsimp only [ζ₀, ζ]
    rw [hl, congrArg Item5RemainderSlot.degree hs]
  have hw : L s₀.word = w := congrArg L (congrArg Item5RemainderSlot.word hs)
  have hk : v.2.2.2.2 = .inl k := rfl
  by_cases hi : i = k
  · subst k
    have hreq : v.childRequests (D := D) H H Γ Γ mask l y i = unaryInheritedRequests s₀ ζ₀ :=
      v.inheritedChild_requests_eq (D := D) H Γ mask l y i hk
    rw [ite_eq_left rfl]
    exact hreq.trans (congrArg₂ unaryInheritedRequests hs hζ)
  · let request (p : Item5RemainderSlot) (b : ℂ) : Item5ChildRequest :=
      if i < k then .newRemainder p b else .oldRemainder p b
    have hreq : v.childRequests (D := D) H H Γ Γ mask l y i =
        [.localTerm (L s₀.word), request s₀ ζ₀] :=
      v.inheritedSibling_requests_eq (D := D) H Γ mask l y k i hk hi
    rw [ite_eq_right hi]
    exact hreq.trans (congrArg₂ (fun value r => [Item5ChildRequest.localTerm value, r])
      hw (congrArg₂ request hs hζ))

/-- Both kinds of fresh covariance mark use the new-side recursive
requests on the restored child slots. The local factor is evaluated
on the original complete label. -/
theorem item5_rootedBranch_covarianceChildRequests {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (k : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)))
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inr k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let s := item5RootedBranchChildRequest a pivot owner u z x i
    let ζ := if c i = .regular ∧ mask i s.legs then (1 + KernelChart.z H')⁻¹ ^ (s.degree / 2) else 0
    let w := (Item5CenteredState.localState D).childPart H' Γ' s.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    v.childRequests (D := D) H H' Γ Γ' mask l y i = [.localTerm w, .newRemainder s ζ] := by
  intro p v l y s ζ w
  have hs : v.childSlot l y i = s :=
    (item5BranchAddressAt_childSlot owner p h c (.inr k) i).trans
      (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i)
  let s₀ := v.childSlot l y i
  let ζ₀ := if c i = .regular ∧ mask i s₀.legs then (1 + KernelChart.z H')⁻¹ ^ (s₀.degree / 2) else 0
  let L := fun e => (Item5CenteredState.localState D).childPart H' Γ' e (c i) a mask i
    (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
  have hl : s₀.legs = s.legs := eq_of_heq (remainderSlot_legs_heq hs)
  have hζ : ζ₀ = ζ := by
    dsimp only [ζ₀, ζ]
    rw [hl, congrArg Item5RemainderSlot.degree hs]
  have hw : L s₀.word = w := congrArg L (congrArg Item5RemainderSlot.word hs)
  have hk : v.2.2.2.2 = .inr k := rfl
  have hreq : v.childRequests (D := D) H H' Γ Γ' mask l y i =
      [.localTerm (L s₀.word), .newRemainder s₀ ζ₀] := by
    simp only [Item5CenteredAddress.childRequests, hk]
    rfl
  exact hreq.trans (congrArg₂ (fun value r => [Item5ChildRequest.localTerm value, r])
    hw (congrArg₂ Item5ChildRequest.newRemainder hs hζ))

end TiltedIsing.Impl.RG.Packet3
