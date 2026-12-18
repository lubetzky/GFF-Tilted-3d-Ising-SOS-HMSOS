-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing

/-! # The local and incoming-ratio changes at a vacuum child birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- At a fresh scalar birth, the selected child reads the changed local
coefficient and the old recursive occurrence with the difference of field
divisors. The selected local change has no ordinary endpoint tag. The earlier
recursive difference vanishes coefficientwise at this chronological switch. -/
theorem childMass_at_birth_eq_local_add_ratio {r m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl i⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun k => Z.history k.val
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let L (Z : Item5PrimitivePrefix D) := (Item5CenteredState.localState D).childPart
      (H Z) (Z.source j) S.word (c i) d.family d.mask i p.1 (.inr ())
    let N (Z : Item5PrimitivePrefix D) := (1 + KernelChart.z (H Z))⁻¹ ^ (S.degree / 2)
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
    childMass X Y j d u v F κ τ i keep =
      W * ((if keep [] then ‖L Y - L X‖ₑ else 0) +
        if c i = .regular ∧ d.mask i S.legs then
          ‖N Y - N X‖ₑ * (X.addressRemainder j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
        else 0) := by
  intro X Y v S H p L N W
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
  let f (k : _) : Pt := (Fin.cast d.vacuum k).elim0
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l f
  let orig := out.2.childSlot l f i
  let W₀ := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i)))
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let marked := X.addressRemainderChange Y j
  let weight := Item5AddressFamily.allSegmentsWeight D τ keep
  have hslot : orig = S := item5VacuumRootedLabelEquiv_symm_childSlot d u v i
  have hpos : pos = p.1 :=
    congrArg Prod.fst (item5VacuumRootedLabelEquiv_symm_complete d u v)
  have hmark : out.2.2.2.2.2 = .inl i := rfl
  have hcomp : out.2.2.2.2.1 i (Finset.mem_univ i) = c i := rfl
  let s := infraredScale D.shell j
  have hsites : item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i =
      wickSpatialSites s S.endpointPositions := by
    calc
      _ = wickSpatialSites s orig.endpointPositions :=
        item5_childSites_eq_subword d.family s (Prod.snd ∘ pos) e out.2.1 i
      _ = _ := congrArg (fun R : Item5RemainderSlot => wickSpatialSites s R.endpointPositions) hslot
  have hW : W₀ = W :=
    congrArg (fun sites => ENNReal.ofReal (Real.exp (κ * wickSpatialLength sites))) hsites
  let requests := out.2.childRequests (D := D) (H X) (H Y) (X.source j) (Y.source j) d.mask l f i
  have he : childMass X Y j d u v F κ τ i keep =
      W * (Item5ChildRequest.addressList old new marked none requests).cutoffMass F weight := by
    unfold childMass
    dsimp only
    let selected : Bool := match out.2.2.2.2.2 with
      | .inl t => decide (i = t)
      | .inr _ => false
    let site := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ selected = false then some j else none
    change W₀ * (Item5ChildRequest.addressList old new marked site requests).cutoffMass F weight = _
    have hpick : selected = true := by simp only [selected, hmark, decide_true]
    have hsite : site = none := by simp only [site, hpick, Bool.true_eq_false, and_false, ite_false]
    rw [hW, hsite]
  rw [he]
  apply congrArg (W * ·)
  let localValue (Z : Item5PrimitivePrefix D) := (Item5CenteredState.localState D).childPart
    (H Z) (Z.source j) orig.word (c i) d.family d.mask i pos (.inr ())
  let factor (Z : Item5PrimitivePrefix D) := if c i = .regular ∧ d.mask i orig.legs then
    (1 + KernelChart.z (H Z))⁻¹ ^ (orig.degree / 2) else 0
  let reqs := [Item5ChildRequest.localTerm (localValue Y - localValue X),
    .oldRemainder orig (factor Y - factor X), .markedRemainder orig (factor Y)]
  have hrequests : requests = reqs := by
    simp only [requests, Item5CenteredAddress.childRequests, hmark, reqs, localValue, factor, hcomp,
      orig, pos, ite_true]
  rw [hrequests, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ k : Fin 3,
    (Item5ChildRequest.addressFamily old new marked none (reqs.get k)).cutoffMass F weight) = _
  have h₀ : reqs.get 0 = .localTerm (localValue Y - localValue X) := rfl
  have h₁ : reqs.get 1 = .oldRemainder orig (factor Y - factor X) := rfl
  have h₂ : reqs.get 2 = .markedRemainder orig (factor Y) := rfl
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
  have hz : (marked orig).cutoffMass F weight = 0 := by
    unfold Item5AddressFamily.cutoffMass
    apply Finset.sum_eq_zero
    intro a _
    rw [show (marked orig).coefficient a = 0 from P.coefficient_addressRemainderChange_eq_zero_at_birth Q j _ a,
      enorm_zero, zero_mul]
  have hL (Z : Item5PrimitivePrefix D) : localValue Z = L Z := by
    unfold localValue L
    rw [congrArg Item5RemainderSlot.word hslot, hpos]
  have hlocal :
      (Item5AddressFamily.single (localValue Y - localValue X)).cutoffMass F weight =
        if keep [] then ‖L Y - L X‖ₑ else 0 := by
    rw [hL, hL]
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, weight,
      Item5AddressFamily.allSegmentsWeight] <;> rfl
  rw [hz, mul_zero, add_zero, hlocal]
  let legEq {a b : Item5RemainderSlot} (hab : a = b) : HEq a.legs b.legs := hab ▸ HEq.rfl
  have hlegs : orig.legs = S.legs := eq_of_heq (legEq hslot)
  have hd : orig.degree = S.degree := congrArg Item5RemainderSlot.degree hslot
  have hR : (old orig).cutoffMass F weight = (old S).cutoffMass F weight :=
    congrArg (fun T : Item5RemainderSlot => (old T).cutoffMass F weight) hslot
  rw [hR]
  simp only [factor, hlegs, hd]
  split_ifs <;> simp [N, old, weight]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
