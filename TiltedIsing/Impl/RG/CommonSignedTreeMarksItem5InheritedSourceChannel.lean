-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchWeight

import Mathlib.Tactic

/-! # Complete labelled channel of an inherited source mark -/

public section

open scoped BigOperators ENNReal
open Classical MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- The positively sourced inherited mark uses the unchanged complete BBF
channel, with the ordered allocation factorial in front of it. -/
theorem wickFactor_inherited_eq_channel (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hi : addr.2.2.2.2 = .inl i) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let L k := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
      (subword e addr.1 k) (addr.2.2.2.1 k (Finset.mem_univ k))) k z).1
    let h := addr.2.1
    addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x =
      (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepDatumNormalization a * (∏ k, ((subword e addr.1 k).length.factorial : ℂ)) *
        renormalizedVertexBBFChannel a (item5CenteredCovariance g L z) h.1.val h.2.val := by
  intro z L h
  unfold wickFactor
  simp only [hi, item5WickMarkCovarianceFactor]
  rw [integral_const_mul, ← jetKernelOneStep_history_covariance_prod]
  simp only [renormalizedVertexBBFChannel, h, L, z, mul_assoc]

/-- At the selected inherited child, both primitive differences vanish on
the common current history. The remaining request is the actual earlier
difference at its allocated word and original field slots. -/
theorem cutoffMass_inheritedChild_eq (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hi : addr.2.2.2.2 = .inl i) (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let slot := addr.childSlot l x i
    (Item5ChildRequest.addressList old new marked none
      (addr.childRequests (D := D) H H Γ Γ mask l x i)).cutoffMass F w =
      if addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖ₑ * (marked slot).cutoffMass F w
      else 0 := by
  classical
  intro slot
  let weight := if addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
    (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0
  let requests := [Item5ChildRequest.localTerm 0, .oldRemainder slot 0, .markedRemainder slot weight]
  have hreq : addr.childRequests (D := D) H H Γ Γ mask l x i = requests := by
    simp only [childRequests, hi, ite_true, sub_self, requests, weight, slot]
  rw [hreq, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ k : Fin 3, (Item5ChildRequest.addressFamily old new marked none
    (requests.get k)).cutoffMass F w) = _
  have h0 : requests.get 0 = .localTerm 0 := rfl
  have h1 : requests.get 1 = .oldRemainder slot 0 := rfl
  have h2 : requests.get 2 = .markedRemainder slot weight := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale,
    enorm_zero, zero_mul, add_zero]
  have hz : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  rw [hz, zero_add]
  unfold weight
  split_ifs <;> simp only [enorm_zero, zero_mul]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
