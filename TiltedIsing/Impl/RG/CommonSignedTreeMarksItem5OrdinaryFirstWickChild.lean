-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChannel

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnary
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedTagProduct
import Mathlib.Tactic

/-! # Initial ordinary children on the original Wick cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

/-- At shell zero the selected ordinary component is regular on both
charts. Its local request has zero coefficient and its recursive
request reads the initial endpoint with its original mask and weight. -/
theorem cutoffMass_child_initial_eq
    {D : KernelChart} {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist 0) (hz : KernelChart.z H = 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hc : addr.2.2.2 i (Finset.mem_univ i) = .regular)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let slot := addr.childSlot l x i
    (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
      none (addr.childRequests (D := D) H Γ mask l x i)).cutoffMass F w =
      if mask i slot.legs then (earlier slot).cutoffMass F w else 0 := by
  classical
  intro slot
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  have he : slot.word = [] := by simp [slot, childSlot, subword]
  have hloc := item5_localChild_ordinary_zero D H hz Γ a mask i z
  have hRequests : addr.childRequests (D := D) H Γ mask l x i =
      [.localTerm 0, .oldRemainder slot (if mask i slot.legs then 1 else 0)] := by
    unfold childRequests
    change [Item5ChildRequest.localTerm ((Item5CenteredState.localState D).childPart H Γ slot.word
      (addr.2.2.2 i (Finset.mem_univ i)) a mask i z (.inr ())),
      Item5ChildRequest.oldRemainder slot (if addr.2.2.2 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs
        then (1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2) else 0)] = _
    rw [he, hc, hloc, hz]
    simp only [true_and, add_zero, inv_one, one_pow]
  rw [hRequests, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ t : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  change (Item5AddressFamily.single 0).cutoffMass F w +
    ((earlier slot).scale (if mask i slot.legs then 1 else 0)).cutoffMass F w = _
  have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  rw [hzero, zero_add, Item5AddressFamily.cutoffMass_scale]
  split_ifs <;> simp

/-- At a complete first-shell ordinary label the tagged mass is
bounded by assigning the required endpoint to one original child
at a time. The full Wick factor and the current links are charged
outside that choice. -/
theorem cutoffMass_initial_tagged_le
    {D : KernelChart} {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist 0) (hz : KernelChart.z H = 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hc : ∀ i, addr.2.2.2 i (Finset.mem_univ i) = .regular)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (tags : Set (Option ℕ)) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks 0 addr.2.1.2.val (Prod.snd ∘ z)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F
        (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      w (fun _ => True) [] links [] * ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ *
        ∑ k : Fin (r + 1), ∏ i : Fin (r + 1),
          let slot := addr.childSlot l x i
          if mask i slot.legs then (earlier slot).cutoffMass F
            (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)) else 0 := by
  classical
  intro z links w
  have h := addr.cutoffMass_tagged_le (D := D) H Γ mask g l x earlier F τ tags
  simp only [ne_eq, not_true_eq_false, false_and, ite_false] at h
  refine h.trans_eq (congrArg (fun u : ENNReal =>
    w (fun _ => True) [] links [] * ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ * u) ?_)
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  exact addr.cutoffMass_child_initial_eq (D := D) H hz Γ mask l x i (hc i) earlier F _

/-- The unchanged unary occurrence at shell zero is the same child
contraction as an inherited unary request supplied with the actual
initial endpoint family. Its mass keeps the original window. -/
theorem cutoffMass_initialUnary_eq_inherited
    {D : KernelChart} {q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist 0) (hz : KernelChart.z H = 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hc : addr.2.2.2 0 (Finset.mem_univ 0) = .regular)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w =
      ((addr.withChildLabel 0).addressChildren (D := D) H H Γ Γ mask g g l x
        earlier earlier earlier).cutoffMass F w := by
  let W := addr.wickFactor (D := D) H Γ mask g l x
  let slot := addr.childSlot l x 0
  let A (i : Fin 1) := Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
    none (addr.childRequests (D := D) H Γ mask l x i)
  let B := (Item5AddressFamily.product A).scale W
  let marked := addr.withChildLabel 0
  have hmarked : marked.2.2.2.2 = .inl 0 := rfl
  have hm : marked.2.2.2.1 0 (Finset.mem_univ 0) = .regular := hc
  have hwick := addr.wickFactor_eq_ordinaryInherited (D := D) H Γ mask g l x 0
  have hr := marked.cutoffMass_inheritedUnary (D := D) H Γ mask g l x earlier earlier earlier F w
    hmarked hm
  change (marked.addressChildren (D := D) H H Γ Γ mask g g l x
      earlier earlier earlier).cutoffMass F w =
    ‖marked.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
      (if mask 0 slot.legs then ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖ₑ *
        (earlier slot).cutoffMass F w else 0) at hr
  simp only [hz, add_zero, inv_one, one_pow, enorm_one, one_mul] at hr
  change W = marked.wickFactor (D := D) H H Γ Γ mask g g l x at hwick
  have hleft :
      (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w = B.cutoffMass F w := by
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks 0 addr.2.1.2.val (Prod.snd ∘ z)
    have hlen := (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
    have hlinks : links = [] := List.length_eq_zero_iff.mp (List.length_ofFn.trans hlen)
    have hf : addr.addressChildren (D := D) H Γ mask g l x earlier = B.withWickLinks links := by
      unfold addressChildren
      simp only [ne_eq, not_true_eq_false, false_and, ite_false]
      rfl
    rw [hf, hlinks, show B.withWickLinks [] = B by cases B; rfl]
  rw [hleft, hr, ← hwick]
  have hB : B.cutoffMass F w = ‖W‖ₑ * (A 0).cutoffMass F w := by
    rw [← one_mul (B.cutoffMass F w), ← tsum_trimOccurrenceMass_eq B F w 1]
    let e : ((i : Fin 1) → (A i).Ix) ≃ (A 0).Ix := Equiv.piUnique fun i => (A i).Ix
    let f := fun v => Item5RemainderSlot.trimOccurrenceMass (A 0) F w 1 v
    calc
      _ = ∑' v : (i : Fin 1) → (A i).Ix, ‖W‖ₑ * f (v 0) :=
        tsum_congr (Item5CenteredAddress.unaryProduct_occurrenceMass A W F w 1)
      _ = _ := by
        rw [ENNReal.tsum_mul_left, show (∑' v : (i : Fin 1) → (A i).Ix, f (v 0)) = ∑' v, f v
          from e.tsum_eq f]
        unfold f
        rw [tsum_trimOccurrenceMass_eq, one_mul]
  have hA : (A 0).cutoffMass F w =
      if mask 0 slot.legs then (earlier slot).cutoffMass F w else 0 :=
    addr.cutoffMass_child_initial_eq (D := D) H hz Γ mask l x 0 hc earlier F w
  exact hB.trans (congrArg (fun z => ‖W‖ₑ * z) hA)

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
