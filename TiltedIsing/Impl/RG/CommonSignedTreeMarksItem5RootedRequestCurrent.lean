-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestOccurrence
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPrefixTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryStep
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestThirdTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence

/-! # The selected inherited request in the mixed prefix -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5CenteredAddress (unaryInheritedRequests unaryInheritedMarkedIndex)
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

private theorem slot_legs_heq {p q : Item5RemainderSlot} (h : p = q) :
    HEq p.legs q.legs := by
  subst q
  rfl

/-- The selected inherited request uses the actual two predecessor
families. Only the current history and source table enter its list of
primitive coefficient factors. -/
theorem rootedRequest_eq_inheritedMarked_of_current (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) :
    let s := item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k
    let H : Hist j := fun i => X.history i.val
    let ζ := if v.2.2.2.1.1 k = .regular ∧ d.mask k s.legs then
      (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    rootedRequest X Y j d pivot v u k = (none, unaryInheritedRequests s ζ) := by
  intro s H ζ
  let K : Hist j := fun i => Y.history i.val
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm
    (v.2.2.2.2.1, v.2.2.2.2.2)
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have hlast : H (Fin.last j) = K (Fin.last j) := hh
  have hz : KernelChart.z K = KernelChart.z H := congrArg Prod.snd hlast.symm
  have hc (e : SourceWord) (c : Item5InputComponent) :=
    Item5CenteredAddress.localComponent_eq_last (D := D) H K hlast (X.source j) e c
  have hreq : a.childRequests (D := D) H K (X.source j) (Y.source j) d.mask l y k =
      a.childRequests (D := D) H H (X.source j) (X.source j) d.mask l y k := by
    rw [← hΓ]
    simp only [Item5CenteredAddress.childRequests, Item5CenteredState.childPart, hc, hz]
  have hsel : a.2.2.2.2 = .inl k := hk
  let s₀ := a.childSlot l y k
  let ζ₀ := if v.2.2.2.1.1 k = .regular ∧ d.mask k s₀.legs then
    (1 + KernelChart.z H)⁻¹ ^ (s₀.degree / 2) else 0
  have hposition : s₀ = item5PinnedBranchChildRequest d.family v.2.1 p k :=
    @item5BranchAddressAt_childSlot (r + 1) d.pairs d.external m d.family v.2.1 u p
      v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2 k
  have hs : s₀ = s := hposition.trans
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k)
  have hlegs : s₀.legs = s.legs := eq_of_heq (slot_legs_heq hs)
  have hζ : ζ₀ = ζ := by
    dsimp only [ζ₀, ζ]
    rw [hlegs, congrArg Item5RemainderSlot.degree hs]
  have hshape : a.childRequests (D := D) H H (X.source j) (X.source j) d.mask l y k =
      unaryInheritedRequests s₀ ζ₀ :=
    a.inheritedChild_requests_eq (D := D) H (X.source j) d.mask l y k hsel
  have hmass' := hshape.trans (congrArg₂ unaryInheritedRequests hs hζ)
  change childRequestTable (D := D) a H K (X.source j) (Y.source j) d.mask l y k = _
  unfold childRequestTable
  simp only [hsel, decide_true, Bool.true_eq_false, and_false, ite_false, hreq, hmass']

private theorem translateInheritedMark_of_tables
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {u : Pt}
    (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
    (hm : Item5SlotTransport marked u)
    {p p' : Option ℕ × List Item5ChildRequest}
    (h : List.Forall₂ (Item5ChildRequest.Translated u) p.2 p'.2)
    {s s' : Item5RemainderSlot} (hs : s.translateSources u = s')
    {ζ ζ' : ℂ} (hp : p = (none, unaryInheritedRequests s ζ))
    (hp' : p' = (none, unaryInheritedRequests s' ζ'))
    (i : (marked s).Ix) (i' : (marked s').Ix) (hi : HEq (hm s i) i') :
    let I (R : Option ℕ × List Item5ChildRequest) :=
      (Item5ChildRequest.addressList old new marked R.1 R.2).Ix
    Item5ChildRequest.translateAddressList ho hn hm p.1 p'.1 h
      ((Equiv.cast (congrArg I hp)).symm (unaryInheritedMarkedIndex old new marked s ζ i)) =
      (Equiv.cast (congrArg I hp')).symm (unaryInheritedMarkedIndex old new marked s' ζ' i') := by
  subst s'
  obtain rfl : hm s i = i' := eq_of_heq hi
  subst p
  subst p'
  exact Item5CenteredAddress.translateUnaryInheritedMarkedIndex ho hn hm s ζ ζ' h i

/-- A positive inherited child keeps one predecessor index at its own
source pin as the parent placement moves. Its embedding commutes with
the original ordered request transport and preserves the common cutoff,
including either choice of tag weight. -/
theorem rootedRequest_inheritedSource_embed_of_current
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 k).length = o + 1)
    (hf : (d.family.words k).length = f + 2) :
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 k ho hf (v.2.2.2.2.1 k)
    let q u := item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k
    let R u := rootedRequest X Y j d pivot v u k
    let I (w : Option ℕ × List Item5ChildRequest) :=
      Item5ChildRequest.addressList old new A w.1 w.2
    let H : Hist j := fun i => X.history i.val
    let ζ u := if v.2.2.2.1.1 k = .regular ∧ d.mask k (q u).legs then
      (1 + KernelChart.z H)⁻¹ ^ ((q u).degree / 2) else 0
    let E u := item5RootedBranchInheritedSourceEquiv d.family pivot v.2.1 k ho hf A T u
      v.2.2.2.2.1 v.2.2.2.2.2
    ∃ embed : ∀ u : Pt, (A (p.atAnchor 0)).Ix ↪ (I (R u)).Ix,
      (∀ u i, rootedRequestEquiv X Y j d pivot v u k (embed 0 i) = embed u i) ∧
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal),
        (∀ i, trimOccurrenceMass (I (R u)) F w W (embed u i) =
          ‖ζ u‖ₑ * trimOccurrenceMass (A (q u)) F w W (E u i)) ∧
        ∀ i, i ∉ Set.range (embed u) → trimOccurrenceMass (I (R u)) F w W i = 0 := by
  intro old new A T p q R I H ζ E
  have hR (u : Pt) : R u = (none, unaryInheritedRequests (q u) (ζ u)) :=
    rootedRequest_eq_inheritedMarked_of_current X Y j d pivot v u k hk hh hΓ
  let C u := Equiv.cast (congrArg (fun t => (I t).Ix) (hR u))
  let selected u := unaryInheritedMarkedIndex old new A (q u) (ζ u)
  have hselected u : Function.Injective (selected u) := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  let embed (u : Pt) : (A (p.atAnchor 0)).Ix ↪ (I (R u)).Ix :=
    ⟨fun i => (C u).symm (selected u (E u i)),
      (C u).symm.injective.comp ((hselected u).comp (E u).injective)⟩
  refine ⟨embed, ?_, ?_⟩
  · intro u i
    have hq : (q 0).translateSources u = q u :=
      item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 k u
    have hE := (item5_rootedBranch_prefixOccurrences_restore X Y j d.family pivot v.2.1 k ho hf
      u v.2.2.2.2.1 v.2.2.2.2.2).2 i
    exact translateInheritedMark_of_tables (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) (rootedRequest_translated X Y j d pivot v u k)
      hq (hR 0) (hR u) (E 0 i) (E u i) hE
  · intro u F w W
    let B := I (none, unaryInheritedRequests (q u) (ζ u))
    have hmass (i : (I (R u)).Ix) : trimOccurrenceMass (I (R u)) F w W i =
        trimOccurrenceMass B F w W (C u i) :=
      Item5CenteredAddress.occurrenceMass_cast (congrArg I (hR u)) F w W i
    constructor
    · intro t
      have ht : C u (embed u t) = selected u (E u t) := (C u).apply_symm_apply _
      rw [hmass, ht]
      rcases Item5CenteredAddress.unaryInheritedRequests_mass_cases old new A (q u) (ζ u) F w W
        (selected u (E u t)) with hz | ⟨t', ht', he⟩
      · exact (hz.2 ⟨E u t, rfl⟩).elim
      · rw [he, (hselected u ht')]
    · intro t ht
      rw [hmass]
      rcases Item5CenteredAddress.unaryInheritedRequests_mass_cases old new A (q u) (ζ u) F w W
        (C u t) with hz | ⟨t', ht', _⟩
      · exact hz.1
      · apply (ht ⟨(E u).symm t', ?_⟩).elim
        change (C u).symm (selected u (E u ((E u).symm t'))) = t
        rw [(E u).apply_symm_apply]
        change C u t = selected u t' at ht'
        exact (congrArg (C u).symm ht'.symm).trans ((C u).symm_apply_apply t)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
