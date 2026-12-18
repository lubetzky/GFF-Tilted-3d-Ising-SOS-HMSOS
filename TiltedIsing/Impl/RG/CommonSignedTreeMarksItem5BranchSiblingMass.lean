-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel

import Mathlib.Tactic

/-! # The local and recursive requests of an arbitrary inherited sibling -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

private theorem ite_decidableEq {α : Type} {p : Prop} (x y : α) (d d' : Decidable p) :
    @ite α p d x y = @ite α p d' x y :=
  congrArg (fun inst => @ite α p inst x y) (Subsingleton.elim d d')

private theorem cutoffMass_localRequest_eq
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (z : ℂ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    (Item5ChildRequest.addressFamily old new marked site (.localTerm z)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) =
        if keep (site.elim [] (fun t => [some t])) then ‖z‖ₑ else 0 := by
  have hweight (tags : List (Option ℕ)) :
      Item5AddressFamily.allSegmentsWeight D τ keep tags [] [] =
        if keep tags then 1 else 0 := by
    unfold Item5AddressFamily.allSegmentsWeight
    let emptyLineSlots : IsEmpty (Fin (([] : List Item5WickLink).length)) :=
      ⟨fun i => i.elim0⟩
    let emptyPathSlots : IsEmpty (Fin (([] : List (Pt × Pt)).length)) :=
      ⟨fun i => i.elim0⟩
    have hlines : (∑ i : Fin (([] : List Item5WickLink).length),
        let edge := ([] : List Item5WickLink).get i
        conditionalRGScaledEdgeLength (infraredScale D.shell edge.shell) edge.black edge.white) = 0 :=
      Fintype.sum_empty _
    have hpaths : (∑ i : Fin (([] : List (Pt × Pt)).length),
        let edge := ([] : List (Pt × Pt)).get i
        conditionalRGScaledEdgeLength (infraredScale D.shell 0) edge.1 edge.2) = 0 :=
      Fintype.sum_empty _
    rw [hlines, hpaths, add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  cases site <;> simp only [Item5ChildRequest.addressFamily, Option.elim_none, Option.elim_some,
    Item5AddressFamily.cutoffMass, Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint,
    Fintype.sum_unique, hweight, mul_ite, mul_one, mul_zero]
  all_goals exact @ite_decidableEq _ _ _ _ _ _

/-- The actual untouched sibling uses the later cursor if it precedes
the mark. Its local term supplies the ordinary tag exactly when the
allocated word is empty and the shell is positive. The same formula
holds for every choice of the endpoint restriction. -/
theorem cutoffMass_inheritedSibling_eq (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i k : Fin (r + 1))
    (hk : addr.2.2.2.2 = .inl k) (hik : i ≠ k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let slot := addr.childSlot l x i
    let comp := addr.2.2.2.1 i (Finset.mem_univ i)
    let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
    let localValue := (Item5CenteredState.localState D).childPart H Γ slot.word comp a mask i pos (.inr ())
    let site := if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none
    let localTags := site.elim [] (fun t => [some t])
    let ζ := (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (Item5ChildRequest.addressList old new marked site
      (addr.childRequests (D := D) H H Γ Γ mask l x i)).cutoffMass F w =
      (if keep localTags then ‖localValue‖ₑ else 0) +
        (if comp = .regular ∧ mask i slot.legs then
          ‖ζ‖ₑ * ((if i < k then new else old) slot).cutoffMass F w else 0) := by
  classical
  intro slot comp pos localValue site localTags ζ w
  let weight := if comp = .regular ∧ mask i slot.legs then ζ else 0
  let request := if i < k then Item5ChildRequest.newRemainder slot weight else .oldRemainder slot weight
  let requests := [Item5ChildRequest.localTerm localValue, request]
  have hr : addr.childRequests (D := D) H H Γ Γ mask l x i = requests := by
    by_cases hi : i < k
    · simp only [childRequests, hk, ite_eq_right hik, ite_eq_left hi, requests, request,
        localValue, weight, ζ, comp, pos, slot]
    · simp only [childRequests, hk, ite_eq_right hik, ite_eq_right hi, requests, request,
        localValue, weight, ζ, comp, pos, slot]
  rw [hr, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ p : Fin 2, (Item5ChildRequest.addressFamily old new marked site (requests.get p)).cutoffMass F w) = _
  have h₀ : requests.get 0 = .localTerm localValue := rfl
  have h₁ : requests.get 1 = request := rfl
  rw [Fin.sum_univ_two, h₀, h₁]
  have hlocal : (Item5ChildRequest.addressFamily old new marked site
      (.localTerm localValue)).cutoffMass F w = if keep localTags then ‖localValue‖ₑ else 0 :=
    cutoffMass_localRequest_eq (D := D) old new marked site localValue F τ keep
  rw [hlocal]
  have hp : (Item5ChildRequest.addressFamily old new marked site request).cutoffMass F w =
      ‖weight‖ₑ * ((if i < k then new else old) slot).cutoffMass F w := by
    by_cases hi : i < k
    · simp only [request, ite_eq_left hi, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
    · simp only [request, ite_eq_right hi, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
  rw [hp]
  unfold weight
  split_ifs <;> simp only [enorm_zero, zero_mul]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
