-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchPreparedMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # Untouched requests of the inherited vacuum channel -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- An untouched child of the vacuum telescope has its actual local
coefficient and its earlier recursive occurrences on the original
cutoff. The cursor follows the order of the telescope. The local tag
belongs to this sibling when its allocated word is empty and the shell
is positive. -/
theorem childMass_inheritedSibling_eq_of_current {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hik : i ≠ k)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let H : Hist j := fun k => X.history k.val
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let L := (Item5CenteredState.localState D).childPart H (X.source j)
      S.word (c i) d.family d.mask i p.1 (.inr ())
    let site := if j ≠ 0 ∧ S.word = [] then [some j] else []
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
    childMass X Y j d u v F κ τ i keep =
      W * ((if keep site then ‖L‖ₑ else 0) +
        if c i = .regular ∧ d.mask i S.legs then
          ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
            ((if i < k then Y.addressRemainder j else X.addressRemainder j) S).cutoffMass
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
  have hmark : out.2.2.2.2.2 = .inl k := rfl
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
  let H' : Hist j := fun k => Y.history k.val
  let requests := out.2.childRequests (D := D) H H (X.source j) (X.source j) d.mask l f i
  have he : childMass X Y j d u v F κ τ i keep =
      W * (Item5ChildRequest.addressList old new marked localSite requests).cutoffMass F weight := by
    unfold childMass
    dsimp only
    let selected : Bool := match out.2.2.2.2.2 with
      | .inl k => decide (i = k)
      | .inr _ => false
    let actualSite := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ selected = false then some j else none
    let actualRequests := out.2.childRequests (D := D) H H' (X.source j) (Y.source j) d.mask l f i
    change W₀ * (Item5ChildRequest.addressList old new marked actualSite actualRequests).cutoffMass
      F weight = _
    have hpick : selected = false := by simp [selected, hmark, hik]
    have hsite : actualSite = localSite := by
      simp only [actualSite, localSite, hpick, and_true]
    have hH' : H (Fin.last j) = H' (Fin.last j) := hH.symm
    have hreq : actualRequests = requests := by
      unfold actualRequests requests
      rw [hΓ]
      exact out.2.childRequests_eq_of_last (D := D) H H' hH' (X.source j) d.mask l f i
    exact congrArg₂ (· * ·) hW
      (congrArg₂ (fun st req => (Item5ChildRequest.addressList old new marked st req).cutoffMass
        F weight) hsite hreq)
  rw [he]
  apply congrArg (W * ·)
  have hsplit := out.2.cutoffMass_inheritedSibling_eq (D := D) H (X.source j) d.mask l f i k
    hmark hik old new marked F τ keep
  let legEq {a b : Item5RemainderSlot} (hab : a = b) : HEq a.legs b.legs := hab ▸ HEq.rfl
  have hlegs : Q.legs = S.legs := eq_of_heq (legEq hslot)
  have hd : Q.degree = S.degree := congrArg Item5RemainderSlot.degree hslot
  have hR : ((if i < k then new else old) Q).cutoffMass F weight =
    ((if i < k then new else old) S).cutoffMass F weight :=
    congrArg (fun R : Item5RemainderSlot => ((if i < k then new else old) R).cutoffMass F weight) hslot
  have hsite : localSite.elim [] (fun t => [some t]) = site := by
    unfold localSite site
    rw [hword]
    split_ifs <;> rfl
  change (Item5ChildRequest.addressList old new marked localSite requests).cutoffMass F weight =
    (if keep (localSite.elim [] fun t => [some t]) then
      ‖(Item5CenteredState.localState D).childPart H (X.source j)
        Q.word (out.2.2.2.2.1 i (Finset.mem_univ i)) d.family d.mask i pos (.inr ())‖ₑ else 0) +
    (if out.2.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ d.mask i Q.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (Q.degree / 2)‖ₑ *
        ((if i < k then new else old) Q).cutoffMass F weight else 0) at hsplit
  rw [hsite, show Q.word = S.word from hword, hcomp, hpos, hlegs, hd, hR] at hsplit
  exact hsplit

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
