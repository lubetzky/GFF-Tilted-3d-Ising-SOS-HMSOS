-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchRelative

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import Mathlib.Tactic

/-! # The shell-zero ordinary endpoint switch at a complete Wick label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (initialEndpointChild)

/-- A shell-zero endpoint child is read at the original cutoff with
the old side, new side or signed difference selected by its occurrence. -/
@[expose] noncomputable def ordinaryEndpointChildMass {D : KernelChart}
    {r n : ℕ} (X Y : Item5PrimitivePrefix D) (k i : Fin r)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) : ENNReal :=
  (initialEndpointChild X Y k i ⟨[], n, l, x⟩).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)

theorem ordinaryEndpointChildMass_translate {D : KernelChart}
    {r n : ℕ} (X Y : Item5PrimitivePrefix D) (k i : Fin r)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ordinaryEndpointChildMass X Y k i F τ keep l (fun j => x j + t) =
      ordinaryEndpointChildMass X Y k i F τ keep l x := by
  by_cases hi : i = k
  · simpa only [ordinaryEndpointChildMass, initialEndpointChild, hi, ite_true] using
      X.addressRemainderChange_zero_ordinary_recenter Y F τ keep l x t
  · simpa only [ordinaryEndpointChildMass, initialEndpointChild, hi, ite_false] using
      (if i < k then Y else X).addressRemainder_zero_ordinary_recenter F τ keep l x t

private theorem ordinaryEndpointChildMass_tagged_self {D : KernelChart}
    {r n : ℕ} (X Y : Item5PrimitivePrefix D) (k : Fin r)
    (F : Item5Cutoff) (τ : ℝ) (tags : Set (Option ℕ)) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    ordinaryEndpointChildMass X Y k k F τ (fun ts => k = k → ∃ u ∈ ts, u ∈ tags) l x = 0 := by
  unfold ordinaryEndpointChildMass
  rw [initialEndpointChild, ite_eq_left rfl, X.addressRemainderChange_zero_ordinary_cutoffMass]
  simp [Item5AddressFamily.allSegmentsWeight]

private theorem ordinaryEndpoint_request_mass {D : KernelChart} {r q n : ℕ}
    (X Y : Item5PrimitivePrefix D) (hh : X.history 0 = Y.history 0)
    (hz : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let H : Hist 0 := fun j => X.history j.val
    let K : Hist 0 := fun j => Y.history j.val
    let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) k z
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let lᵢ := Prod.fst ∘ z ∘ (a.words i).get
    let xᵢ := Prod.snd ∘ z ∘ (a.words i).get
    (Item5ChildRequest.addressList (X.addressRemainder 0) (Y.addressRemainder 0)
      (X.addressRemainderChange Y 0) none
      (addr.childRequests (D := D) H K (X.source 0) (Y.source 0) mask l x i)).cutoffMass
      F (Item5AddressFamily.allSegmentsWeight D τ keep) =
      if mask i lᵢ then ordinaryEndpointChildMass X Y k i F τ keep lᵢ xᵢ else 0 := by
  intro H K addr l x lᵢ xᵢ
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let slot := addr.childSlot l x i
  have hpos : jetKernelOneStepOccurrences addr.2.2.1 l x = z := by
    funext v
    refine Fin.addCases (fun v => ?_) (fun v => ?_) v
    · simp [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt]
    · simp [jetKernelOneStepOccurrences, l, x]
  have hslot : slot = ⟨[], (a.words i).length, lᵢ, xᵢ⟩ := by
    simp only [slot, Item5CenteredAddress.childSlot, hpos, subword, List.length_nil, List.ofFn_zero]
    rfl
  have hH : KernelChart.z H = 0 := hz
  have hK : KernelChart.z K = 0 := by
    change (Y.history 0).2 = 0
    rw [← hh]
    exact hz
  by_cases hik : i = k
  · subst k
    have hr := addr.cutoffMass_ordinary_inheritedChild_eq (D := D) H K hh (X.source 0) (Y.source 0)
      mask l x i rfl (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F w
    dsimp only at hr
    rw [hr]
    change (if Item5InputComponent.regular = .regular ∧ mask i slot.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖ₑ *
        (X.addressRemainderChange Y 0 slot).cutoffMass F w else 0) = _
    have hl : mask i slot.legs = mask i lᵢ :=
      congrArg (fun v => mask i (Prod.fst ∘ v ∘ (a.words i).get)) hpos
    rw [hl, hslot]
    simp only [true_and, hH, add_zero, inv_one, one_pow, enorm_one, one_mul,
      ordinaryEndpointChildMass, initialEndpointChild, ite_true, w]
  · let O := X.addressRemainder 0
    let N := Y.addressRemainder 0
    let M := X.addressRemainderChange Y 0
    let R : ℂ := if mask i lᵢ then 1 else 0
    have hreq : addr.childRequests (D := D) H K (X.source 0) (Y.source 0) mask l x i =
        if i < k then [.localTerm 0, .newRemainder slot R]
        else [.localTerm 0, .oldRemainder slot R] := by
      have hzeroOld := item5_localChild_ordinary_zero D H hH (X.source 0) a mask i z
      have hzeroNew := item5_localChild_ordinary_zero D K hK (Y.source 0) a mask i z
      have hword : (addr.childSlot l x i).word = [] := congrArg Item5RemainderSlot.word hslot
      have hlegs : mask i (addr.childSlot l x i).legs = mask i lᵢ :=
        congrArg (fun v => mask i (Prod.fst ∘ v ∘ (a.words i).get)) hpos
      unfold Item5CenteredAddress.childRequests
      simp only [show addr.2.2.2.2 = .inl k from rfl, hik, ite_false, hH, hK, add_zero,
        inv_one, one_pow, hword, hpos, show addr.2.2.2.1 i (Finset.mem_univ i) = .regular from rfl,
        hzeroOld, hzeroNew, true_and, hlegs, R]
      rfl
    have hsingle : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
    have hlist (req : Item5ChildRequest) :
        (Item5ChildRequest.addressList O N M none [.localTerm 0, req]).cutoffMass F w =
          (Item5ChildRequest.addressFamily O N M none req).cutoffMass F w := by
      rw [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
      change (∑ j : Fin 2, _) = _
      rw [Fin.sum_univ_two]
      change (Item5AddressFamily.single 0).cutoffMass F w + _ = _
      rw [hsingle, zero_add]
      rfl
    change (Item5ChildRequest.addressList O N M none _).cutoffMass F w = _
    rw [hreq]
    by_cases hi : i < k
    · rw [ite_eq_left hi, hlist]
      change (N slot |>.scale R).cutoffMass F w = _
      rw [Item5AddressFamily.cutoffMass_scale, hslot]
      by_cases hm : mask i lᵢ <;>
        simp only [R, hm, ite_true, ite_false, enorm_one, enorm_zero, one_mul, zero_mul,
          ordinaryEndpointChildMass, initialEndpointChild, hik, hi, N, w]
    · rw [ite_eq_right hi, hlist]
      change (O slot |>.scale R).cutoffMass F w = _
      rw [Item5AddressFamily.cutoffMass_scale, hslot]
      by_cases hm : mask i lᵢ <;>
        simp only [R, hm, ite_true, ite_false, enorm_one, enorm_zero, one_mul, zero_mul,
          ordinaryEndpointChildMass, initialEndpointChild, hik, hi, O, w]

/-- Sum the possible tag locations over the actual siblings. The initial
difference has no ordinary tag, so the selected occurrence is erased
from the tag sum. The unrestricted row uses the same child factors. -/
theorem ordinaryEndpoint_wick_cutoff_le_product {D : KernelChart} {r q n : ℕ}
    (X Y : Item5PrimitivePrefix D) (hh : X.history 0 = Y.history 0)
    (hz : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt)
    (F : Item5Cutoff) (τ : ℝ) (tags : Set (Option ℕ)) (tag : Bool) :
    let H : Hist 0 := fun j => X.history j.val
    let K : Hist 0 := fun j => Y.history j.val
    let g := (X.paired 0).value
    let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) k z
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let B (keep : List (Option ℕ) → Prop) (i : Fin (r + 1)) :=
      let lᵢ := Prod.fst ∘ z ∘ (a.words i).get
      let xᵢ := Prod.snd ∘ z ∘ (a.words i).get
      if mask i lᵢ then ordinaryEndpointChildMass X Y k i F τ keep lᵢ xᵢ else 0
    (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) mask g g l x
      (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
        (w (fun ts => tag = true → ∃ u ∈ ts, u ∈ tags)) ≤
      w (fun _ => True) [] (item5WickLinks 0 h.2.val (Prod.snd ∘ z)) [] *
        ‖addr.wickFactor (D := D) H K (X.source 0) (Y.source 0) mask g g l x‖ₑ *
        (if tag then ∑ p ∈ Finset.univ.erase k, ∏ i, B (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) i
         else ∏ i, B (fun _ => True) i) := by
  intro H K g addr l x w B
  have hpos : jetKernelOneStepOccurrences addr.2.2.1 l x = z := by
    funext v
    refine Fin.addCases (fun v => ?_) (fun v => ?_) v
    · simp [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt]
    · simp [jetKernelOneStepOccurrences, l, x]
  let O := X.addressRemainder 0
  let N := Y.addressRemainder 0
  let M := X.addressRemainderChange Y 0
  have hB (i : Fin (r + 1)) (keep : List (Option ℕ) → Prop) :
      (Item5ChildRequest.addressList O N M none
        (addr.childRequests (D := D) H K (X.source 0) (Y.source 0) mask l x i)).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ keep) = B keep i :=
    ordinaryEndpoint_request_mass X Y hh hz a h mask k i z F τ keep
  cases tag
  · have hc := addr.cutoffMass_marked_allSegments (D := D) H K (X.source 0) (Y.source 0)
      mask g g l x O N M F τ
    dsimp only at hc
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, hpos] at hc
    simp_rw [hB] at hc
    simp only [Bool.false_eq_true, false_implies, ite_false]
    rw [show h.2.val = addr.2.1.2.val from rfl]
    exact hc.le.trans_eq rfl
  · have hc := addr.cutoffMass_tagged_le (D := D) H K (X.source 0) (Y.source 0)
      mask g g l x O N M F τ tags
    dsimp only at hc
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, hpos] at hc
    simp_rw [hB] at hc
    simp only [ite_true, true_implies]
    refine hc.trans_eq ?_
    congr 1
    let f (p : Fin (r + 1)) := ∏ i, B (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) i
    change (∑ p, f p) = ∑ p ∈ Finset.univ.erase k, f p
    have hk : B (fun ts => k = k → ∃ u ∈ ts, u ∈ tags) k = 0 := by
      dsimp only [B]
      rw [ordinaryEndpointChildMass_tagged_self]
      exact ite_self _
    have hz₀ : f k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ k), hz₀, add_zero]

end TiltedIsing.Impl.RG.Packet3
