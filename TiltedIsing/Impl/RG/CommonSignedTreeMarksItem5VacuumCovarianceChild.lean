-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumSiblingRequest

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

/-! # The new-side requests of a vacuum covariance birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- Both covariance marks have the same new-side child on the original
cutoff. The tag stays on the untouched local or recursive occurrence. -/
theorem childMass_covariance_eq_new {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (k : Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let H : Hist j := fun k => Y.history k.val
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let L := (Item5CenteredState.localState D).childPart H (Y.source j)
      S.word (c i) d.family d.mask i p.1 (.inr ())
    let site := if j ≠ 0 ∧ S.word = [] then [some j] else []
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
    childMass X Y j d u v F κ τ i keep =
      W * ((if keep site then ‖L‖ₑ else 0) +
        if c i = .regular ∧ d.mask i S.legs then
          ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
            (Y.addressRemainder j S).cutoffMass
              F (Item5AddressFamily.allSegmentsWeight D τ keep)
        else 0) := by
  intro v S H p L site W
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
  let f (k : _) : Pt := (Fin.cast d.vacuum k).elim0
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l f
  let Q := out.2.childSlot l f i
  let W₀ := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i)))
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let marked := X.addressRemainderChange Y j
  let weight := Item5AddressFamily.allSegmentsWeight D τ keep
  have hslot : Q = S := item5VacuumRootedLabelEquiv_symm_childSlot d u v i
  have hpos : pos = p.1 :=
    congrArg Prod.fst (item5VacuumRootedLabelEquiv_symm_complete d u v)
  have hmark : out.2.2.2.2.2 = .inr k := rfl
  have hcomp : out.2.2.2.2.1 i (Finset.mem_univ i) = c i := rfl
  have hword : subword e out.2.1 i = S.word := congrArg Item5RemainderSlot.word hslot
  let s := infraredScale D.shell j
  have hsites : item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i =
      wickSpatialSites s S.endpointPositions := by
    calc
      _ = wickSpatialSites s Q.endpointPositions :=
        item5_childSites_eq_subword d.family s (Prod.snd ∘ pos) e out.2.1 i
      _ = _ := congrArg (fun R : Item5RemainderSlot => wickSpatialSites s R.endpointPositions) hslot
  have hW : W₀ = W :=
    congrArg (fun sites => ENNReal.ofReal (Real.exp (κ * wickSpatialLength sites))) hsites
  let localSite : Option ℕ := if j ≠ 0 ∧ subword e out.2.1 i = [] then some j else none
  let H' : Hist j := fun k => X.history k.val
  let requests := out.2.childRequests (D := D) H' H (X.source j) (Y.source j) d.mask l f i
  have he : childMass X Y j d u v F κ τ i keep =
      W * (Item5ChildRequest.addressList old new marked localSite requests).cutoffMass F weight := by
    unfold childMass
    dsimp only
    let selected : Bool := match out.2.2.2.2.2 with
      | .inl t => decide (i = t)
      | .inr _ => false
    let actualSite := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ selected = false then some j else none
    let actualRequests := out.2.childRequests (D := D) H' H (X.source j) (Y.source j) d.mask l f i
    change W₀ * (Item5ChildRequest.addressList old new marked actualSite actualRequests).cutoffMass
      F weight = _
    have hpick : selected = false := by simp only [selected, hmark]
    have hsite : actualSite = localSite := by
      simp only [actualSite, localSite, hpick, and_true]
    exact congrArg₂ (· * ·) hW
      (congrArg₂ (fun st req => (Item5ChildRequest.addressList old new marked st req).cutoffMass
        F weight) hsite rfl)
  rw [he]
  apply congrArg (W * ·)
  let localValue := (Item5CenteredState.localState D).childPart H (Y.source j)
    Q.word (c i) d.family d.mask i pos (.inr ())
  let factor := if c i = .regular ∧ d.mask i Q.legs then
    (1 + KernelChart.z H)⁻¹ ^ (Q.degree / 2) else 0
  have hrequests : requests = [.localTerm localValue, .newRemainder Q factor] := by
    simp only [requests, Item5CenteredAddress.childRequests, hmark, localValue, factor, hcomp, Q, pos]
  rw [hrequests, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  let localFamily := localSite.elim (Item5AddressFamily.single localValue)
    (fun t => (Item5AddressFamily.single localValue).atOrdinaryEndpoint (some t))
  change (∑ i : Fin 2, Item5AddressFamily.cutoffMass
      (Item5ChildRequest.addressFamily old new marked localSite
        (([.localTerm localValue, .newRemainder Q factor] : List Item5ChildRequest).get i)) F weight) = _
  rw [Fin.sum_univ_two]
  let reqs : List Item5ChildRequest := [.localTerm localValue, .newRemainder Q factor]
  have h₀ : Item5ChildRequest.addressFamily old new marked localSite (reqs.get 0) = localFamily := by
    unfold localFamily
    cases localSite <;> rfl
  have h₁ : Item5ChildRequest.addressFamily old new marked localSite (reqs.get 1) =
      (new Q).scale factor := by
    cases localSite <;> rfl
  change (Item5ChildRequest.addressFamily old new marked localSite (reqs.get 0)).cutoffMass F weight +
    (Item5ChildRequest.addressFamily old new marked localSite (reqs.get 1)).cutoffMass F weight = _
  rw [h₀, h₁, Item5AddressFamily.cutoffMass_scale]
  let legEq {a b : Item5RemainderSlot} (hab : a = b) : HEq a.legs b.legs := hab ▸ HEq.rfl
  have hlegs : Q.legs = S.legs := eq_of_heq (legEq hslot)
  have hd : Q.degree = S.degree := congrArg Item5RemainderSlot.degree hslot
  have hR : (new Q).cutoffMass F weight = (new S).cutoffMass F weight :=
    congrArg (fun R : Item5RemainderSlot => (new R).cutoffMass F weight) hslot
  have hL : localValue = L := by
    unfold localValue L
    rw [congrArg Item5RemainderSlot.word hslot, hpos]
  have hsite : localSite.elim [] (fun t => [some t]) = site := by
    unfold localSite site
    rw [hword]
    split_ifs <;> rfl
  have hlocal : localFamily.cutoffMass F weight =
      if keep (localSite.elim [] (fun t => [some t])) then ‖localValue‖ₑ else 0 := by
    unfold localFamily
    cases localSite <;> simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
      Item5AddressFamily.atOrdinaryEndpoint, weight, Item5AddressFamily.allSegmentsWeight] <;> rfl
  rw [hlocal, hsite, hL, hR]
  simp only [factor, hlegs, hd]
  split_ifs <;> simp [new, weight]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
