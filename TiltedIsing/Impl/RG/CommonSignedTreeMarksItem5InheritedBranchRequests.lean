-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence

/-! # Ordered requests of inherited branching occurrences -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)
open Item5ChildRequest

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- At the selected child the first two requests vanish individually.
The remaining request has the original slot and normalization, for any
number of children and any ordered allocation. -/
theorem inheritedChild_requests_eq (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k) :
    let s := addr.childSlot l x k
    let z := if addr.2.2.2.1 k (Finset.mem_univ k) = .regular ∧ mask k s.legs then
      (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    addr.childRequests (D := D) H H Γ Γ mask l x k = unaryInheritedRequests s z := by
  simp only [childRequests, hk, ite_true, sub_self]

/-- An untouched sibling has a local request and exactly one recursive
request. The original order determines whether that request uses the old
or new predecessor. -/
theorem inheritedSibling_requests_eq (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k i : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k) (hi : i ≠ k) :
    let s := addr.childSlot l x i
    let c := addr.2.2.2.1 i (Finset.mem_univ i)
    let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
    let v := (Item5CenteredState.localState D).childPart H Γ s.word c a mask i pos (.inr ())
    let z := if c = .regular ∧ mask i s.legs then
      (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    addr.childRequests (D := D) H H Γ Γ mask l x i =
      [.localTerm v, if i < k then .newRemainder s z else .oldRemainder s z] := by
  intro s c pos v z
  by_cases h : i < k <;> simp only [childRequests, hk, hi, h, ite_true, ite_false, s, c, pos, v, z]

/-- On an untouched child's original two-request list, the local
occurrence keeps its site tag and the recursive occurrence keeps the
cutoff and tags of its predecessor. -/
theorem inheritedSibling_requestMass_cases
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (s : Item5RemainderSlot) (useNew : Prop) [Decidable useNew]
    (v z : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let B := if useNew then new else old
    let R := [.localTerm v, if useNew then .newRemainder s z else .oldRemainder s z]
    let A := addressList old new marked site R
    ∀ i : A.Ix,
      (∃ t : (addressFamily old new marked site (.localTerm v)).Ix,
        i.1 = 0 ∧ trimOccurrenceMass A F w W i =
          trimOccurrenceMass (addressFamily old new marked site (.localTerm v)) F w W t) ∨
      ∃ b : (B s).Ix, i.1 = 1 ∧ trimOccurrenceMass A F w W i =
        ‖z‖ₑ * trimOccurrenceMass (B s) F w W b := by
  intro B R A i
  let U (k : Fin 2) := addressFamily old new marked site (R.get k)
  change (Σ k : Fin 2, (U k).Ix) at i
  obtain ⟨k, i⟩ := i
  have he := bindUniv_occurrenceMass U F w W ⟨k, i⟩
  obtain h | h := Fin.eq_zero_or_eq_succ k
  · subst k
    exact Or.inl ⟨i, rfl, he⟩
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    have hU : U (Fin.succ 0) = (B s).scale z := by
      change addressFamily old new marked site
        (if useNew then .newRemainder s z else .oldRemainder s z) =
          ((if useNew then new else old) s).scale z
      by_cases hnew : useNew
      · rw [ite_eq_left hnew, ite_eq_left hnew]
        cases site <;> rfl
      · rw [ite_eq_right hnew, ite_eq_right hnew]
        cases site <;> rfl
    let b : (B s).Ix := Equiv.cast (congrArg Item5AddressFamily.Ix hU) i
    exact Or.inr ⟨b, rfl, he.trans
      ((occurrenceMass_cast hU F w W i).trans (scale_occurrenceMass (B s) z F w W b))⟩

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
