-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveEnvelopeTarget

import Mathlib.Tactic

/-! # Inherited two-child rows on the common cutoff -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

variable {D : KernelChart} {q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)} {e : SourceWord}

/-- On a strictly inherited row with mark in slot zero, the sibling's
request stays on the old side of the chronological cursor. Its local
and recursive requests remain distinct even when one vanishes. -/
theorem inheritedRightRequests (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (hi : addr.2.2.2.2 = .inl 0) :
    let slot := addr.childSlot l x 1
    let comp := addr.2.2.2.1 1 (Finset.mem_univ 1)
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    addr.childRequests (D := D) H H Γ Γ mask l x 1 =
      [.localTerm ((Item5CenteredState.localState D).childPart H Γ slot.word comp a mask 1 z (.inr ())),
        .oldRemainder slot (if comp = .regular ∧ mask 1 slot.legs
          then (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0)] := by
  intro slot comp z
  simp only [childRequests, hi, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    not_lt_zero, slot, comp, z]

/-- The actual retained, complete Wick address on a two-child cutoff
has two tagged terms, one for the inherited child and one for its
distinct sibling. The current line weights multiply the already
evaluated signed Wick factor. -/
theorem cutoffMass_sourceSplit_tagged_le (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ)
    (hi : addr.2.2.2.2 = .inl 0) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let A (i : Fin 2) :=
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ i ≠ 0 then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H Γ Γ mask l x i)
    let mass (i : Fin 2) (keep : List (Option ℕ) → Prop) :=
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
      (A i).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
    let all := fun _ : List (Option ℕ) => True
    let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let line := ‖addr.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
      ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) k).1
        (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ tag) ≤
      line * (mass 0 tag * mass 1 all + mass 0 all * mass 1 tag) := by
  classical
  intro s z h A mass all tag line
  have hrow := addr.cutoffMass_sourceBranch_tagged_le (D := D) H H Γ Γ mask g g l x
    old new marked F hκ τ tags
  have hsum : ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ tag) ≤
      line * (∑ k : Fin 2, ∏ i : Fin 2, mass i (fun ts => i = k → tag ts)) := by
    simpa only [hi, decide_eq_false_iff_not] using hrow
  refine hsum.trans_eq ?_
  congr 1
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, one_ne_zero, zero_ne_one, false_implies,
    true_implies]
  rfl

/-- With zero required activity on the preceding remainders the actual
tagged two-child cutoff is zero. A running local source carries no
ordinary tag, even when its coefficient is nonzero. -/
theorem cutoffMass_sourceSplit_tagged_eq_zero_of_children (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ)
    (hi : addr.2.2.2.2 = .inl 0) (he : subword e addr.1 1 ≠ []) :
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags)
    (marked (addr.childSlot l x 0)).cutoffMass F w = 0 →
    (old (addr.childSlot l x 1)).cutoffMass F w = 0 →
    (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w = 0 := by
  classical
  intro w hmark hold
  have hrow := addr.cutoffMass_sourceSplit_tagged_le (D := D) H Γ mask g l x old new marked F tags hκ τ hi
  dsimp only at hrow
  simp only [ne_eq, not_true_eq_false, and_false, ite_false, he, false_and] at hrow
  have hm := addr.cutoffMass_inheritedChild_eq (D := D) H Γ mask l x 0 hi old new marked F w
  dsimp only at hm
  rw [hmark, mul_zero, ite_self] at hm
  have ho : (Item5ChildRequest.addressList old new marked none
      (addr.childRequests (D := D) H H Γ Γ mask l x 1)).cutoffMass F w = 0 := by
    let slot := addr.childSlot l x 1
    let comp := addr.2.2.2.1 1 (Finset.mem_univ 1)
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let localValue := (Item5CenteredState.localState D).childPart H Γ slot.word comp a mask 1 z (.inr ())
    let weight := if comp = .regular ∧ mask 1 slot.legs then
      (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0
    let requests := [Item5ChildRequest.localTerm localValue, .oldRemainder slot weight]
    have hreq : addr.childRequests (D := D) H H Γ Γ mask l x 1 = requests :=
      addr.inheritedRightRequests (D := D) H Γ mask l x hi
    rw [hreq, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ i : Fin 2, (Item5ChildRequest.addressFamily old new marked none
      (requests.get i)).cutoffMass F w) = _
    have h0 : requests.get 0 = .localTerm localValue := rfl
    have h1 : requests.get 1 = .oldRemainder slot weight := rfl
    rw [Fin.sum_univ_two, h0, h1]
    simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale,
      show (old slot).cutoffMass F w = 0 from hold, mul_zero, add_zero]
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w,
      Item5AddressFamily.allSegmentsWeight]
  dsimp only [w] at hm ho
  rw [hm, ho] at hrow
  simp only [mul_zero, zero_mul, add_zero, nonpos_iff_eq_zero, mul_eq_zero] at hrow
  exact hrow.resolve_left (by positivity)

private theorem cutoffMass_zero_at_of_sourceOccurrenceEnvelope {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (h : Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) 0)
    (u : Pt) (r : Item5RelativeSourceSlot m) : (A (r.atAnchor u)).cutoffMass F w = 0 := by
  have hmass := item5SourceAddressMassAtPin_le_of_occurrenceEnvelope A (pull m) F w κ b s t u h
  rw [item5SourceAddressMassAtPin_eq_tsum_relative] at hmass
  have hz : r.weight κ b s t u * (A (r.atAnchor u)).cutoffMass F w = 0 :=
    le_antisymm ((ENNReal.le_tsum (f := fun r : Item5RelativeSourceSlot m =>
      r.weight κ b s t u * (A (r.atAnchor u)).cutoffMass F w) r).trans hmass) zero_le
  exact (mul_eq_zero.mp hz).resolve_left (by unfold Item5RelativeSourceSlot.weight; positivity)

/-- The zero-activity test for the actual mixed two-child cutoff. The only
child estimates invoked are the zero-cap tagged predecessor envelopes
on their original sourced remainder addresses. -/
theorem cutoffMass_sourceSplit_tagged_eq_zero_of_occurrenceEnvelopes
    (addr : Item5CenteredAddress a e) (X Y : Item5PrimitivePrefix D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (τ : ℝ)
    (hi : addr.2.2.2.2 = .inl 0) (he : subword e addr.1 1 ≠ [])
    (T : Item5PositiveAddressTransport D) {m₀ m₁ : ℕ}
    (r₀ : Item5RelativeSourceSlot m₀) (r₁ : Item5RelativeSourceSlot m₁) (u₀ u₁ : Pt)
    (h₀ : addr.childSlot l x 0 = r₀.atAnchor u₀)
    (h₁ : addr.childSlot l x 1 = r₁.atAnchor u₁) :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags)
    Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y j) (T.marked X Y j m₀) F w κ b s s) 0 →
    Env (item5RelativeOccurrenceRow (X.addressRemainder j) (T.remainder X j m₁) F w κ b s s) 0 →
    (addr.addressChildren (D := D) H H Γ Γ mask g g l x
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w = 0 := by
  intro s w hm ho
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  apply addr.cutoffMass_sourceSplit_tagged_eq_zero_of_children (D := D) H Γ mask g l x
    (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F tags hκ τ hi he
  · rw [h₀]
    exact cutoffMass_zero_at_of_sourceOccurrenceEnvelope _ _ F w κ b s s hb hs hm u₀ r₀
  · rw [h₁]
    exact cutoffMass_zero_at_of_sourceOccurrenceEnvelope _ _ F w κ b s s hb hs ho u₁ r₁

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
