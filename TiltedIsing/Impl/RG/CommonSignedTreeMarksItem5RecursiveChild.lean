-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredCarryAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredParts

import Mathlib.Tactic

/-! # Recursive coefficient requests at an actual centered Wick mark -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A leaf already evaluates at the current shell. The other terms request
a signed coefficient at exactly one unshifted incoming remainder slot. -/
inductive Item5ChildRequest
  | localTerm (value : ℂ)
  | oldRemainder (slot : Item5RemainderSlot) (weight : ℂ)
  | newRemainder (slot : Item5RemainderSlot) (weight : ℂ)
  | markedRemainder (slot : Item5RemainderSlot) (weight : ℂ)

/-- Substitute the three incoming coefficient families without altering the
geometry, the Wick sign or the allocation of the original child. -/
def Item5ChildRequest.eval (old new marked : Item5RemainderSlot → ℂ) : Item5ChildRequest → ℂ
  | .localTerm z => z
  | .oldRemainder slot z => z * old slot
  | .newRemainder slot z => z * new slot
  | .markedRemainder slot z => z * marked slot

namespace Item5CenteredAddress

variable {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- On a selected child split the normalized difference into an inherited
request and a primitive normalization term. Unchanged siblings use the
old or new incoming coefficient according to the ordered product telescope.
Each query uses the original allocation, field slots and center positions. -/
noncomputable def childRequests {D : KernelChart} {j : ℕ}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) : List Item5ChildRequest := by
  classical
  let slot := addr.childSlot l x i
  let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
  let component := addr.2.2.2.1 i (Finset.mem_univ i)
  let localValue (h : Hist j) (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
    (Item5CenteredState.localState D).childPart h γ slot.word component a mask i pos (.inr ())
  let weight (h : Hist j) :=
    if component = .regular ∧ mask i slot.legs then (1 + KernelChart.z h)⁻¹ ^ (slot.degree / 2)
    else 0
  exact match addr.2.2.2.2 with
  | .inl k =>
    if i = k then
      [.localTerm (localValue H' Γ' - localValue H Γ), .oldRemainder slot (weight H' - weight H),
        .markedRemainder slot (weight H')]
    else if i < k then [.localTerm (localValue H' Γ'), .newRemainder slot (weight H')]
    else [.localTerm (localValue H Γ), .oldRemainder slot (weight H)]
  | .inr _ => [.localTerm (localValue H' Γ'), .newRemainder slot (weight H')]

private theorem child_coefficient_eq_weighted_remainder {D : KernelChart} {j : ℕ}
    (addr : Item5CenteredAddress a e) (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    let slot := addr.childSlot l x i
    let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
    let component := addr.2.2.2.1 i (Finset.mem_univ i)
    (item5CenteredChild a mask (V.component H Γ slot.word component) i pos).2 =
      (if component = .regular ∧ mask i slot.legs then
          (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0) * slot.read V +
        (Item5CenteredState.localState D).childPart H Γ slot.word component a mask i pos (.inr ()) := by
  classical
  intro slot pos component
  rw [← V.sum_childPart H Γ slot.word component a mask i pos]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Item5CenteredState.childPart]
  change (if component = .regular ∧ mask i slot.legs then
      (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) * slot.read V else 0) + _ = _
  split_ifs <;> simp only [zero_mul]

/-- The linear requests reassemble the actual marked or unmarked child
factor. The inherited request remains a difference at one child slot. -/
theorem sum_childRequests {D : KernelChart} {j : ℕ}
    (addr : Item5CenteredAddress a e) (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    let coeff (U : Item5CenteredState D) (h : Hist j)
        (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (k : Fin (r + 1)) :=
      (item5CenteredChild a mask
        (U.component h γ (addr.childSlot l x k).word (addr.2.2.2.1 k (Finset.mem_univ k))) k
        (jetKernelOneStepOccurrences addr.2.2.1 l x)).2
    ((addr.childRequests (D := D) H H' Γ Γ' mask l x i).map
      (Item5ChildRequest.eval (fun s => s.read V) (fun s => s.read W)
        (fun s => s.read W - s.read V))).sum =
      item5MarkedChildFactor addr.2.2.2.2 (coeff V H Γ) (coeff W H' Γ') i := by
  classical
  intro coeff
  have hv : coeff V H Γ i = _ := addr.child_coefficient_eq_weighted_remainder V H Γ mask l x i
  have hw : coeff W H' Γ' i = _ := addr.child_coefficient_eq_weighted_remainder W H' Γ' mask l x i
  cases hm : addr.2.2.2.2 with
  | inl k =>
    by_cases heq : i = k
    · subst k
      simp only [childRequests, item5MarkedChildFactor, hm, ite_true, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Item5ChildRequest.eval, hv, hw]
      ring
    · by_cases hlt : i < k
      · simp only [childRequests, item5MarkedChildFactor, hm, heq, hlt, ite_true, ite_false,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Item5ChildRequest.eval, hw]
        exact add_comm _ _
      · simp only [childRequests, item5MarkedChildFactor, hm, heq, hlt, ite_false, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Item5ChildRequest.eval, hv]
        exact add_comm _ _
  | inr k =>
    simp only [childRequests, item5MarkedChildFactor, hm, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Item5ChildRequest.eval, hw]
    ring

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
