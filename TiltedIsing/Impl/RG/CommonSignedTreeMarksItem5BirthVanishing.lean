-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressPrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedCovarianceZero
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex
import Mathlib.Tactic

/-! # Vanishing of the marked predecessor at its chronological birth -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily Item5ChildRequest
open Item5CenteredAddress (unaryInheritedRequests)

private theorem coefficient_inheritedRequests_eq_zero
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (z : ℂ) (hz : ∀ i, (marked s).coefficient i = 0)
    (i : (addressList old new marked none (unaryInheritedRequests s z)).Ix) :
    (addressList old new marked none (unaryInheritedRequests s z)).coefficient i = 0 := by
  rcases i with ⟨k, i⟩
  change (addressFamily old new marked none ((unaryInheritedRequests s z).get k)).coefficient i = 0
  fin_cases k
  · change (addressFamily old new marked none (.localTerm 0)).coefficient i = 0
    rfl
  · exact zero_mul ((old s).coefficient i)
  · exact (congrArg (z * ·) (hz i)).trans (mul_zero z)

private theorem Item5CenteredAddress.coefficient_addressChildren_eq_zero_of_same
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hz : ∀ s i, (marked s).coefficient i = 0)
    (i : (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).Ix) :
    (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).coefficient i = 0 := by
  classical
  cases h : addr.2.2.2.2 with
  | inr k =>
    simp only [addressChildren, withWickLinks, scale, addr.wickFactor_covariance_eq_zero H Γ mask
      g l x k h, zero_mul]
  | inl k =>
    let L (v : Fin (r + 1)) :=
      addressList old new marked
        (if j ≠ 0 ∧ subword e addr.1 v = [] ∧ (match addr.2.2.2.2 with
          | .inl t => decide (v = t)
          | .inr _ => false) = false then some j else none)
        (addr.childRequests (D := D) H H Γ Γ mask l x v)
    have hL : L k = addressList old new marked none
        (unaryInheritedRequests (addr.childSlot l x k)
          (if addr.2.2.2.1 k (Finset.mem_univ k) = .regular ∧
            mask k (addr.childSlot l x k).legs then
            (1 + KernelChart.z H)⁻¹ ^ ((addr.childSlot l x k).degree / 2) else 0)) := by
      simp only [L, h, decide_true, Bool.true_eq_false, and_false, ite_false,
        addr.inheritedChild_requests_eq (D := D) H Γ mask l x k h]
    change addr.wickFactor (D := D) H H Γ Γ mask g g l x *
      (∏ v, (L v).coefficient (i v)) = 0
    have hzero : ∀ u : (L k).Ix, (L k).coefficient u = 0 := by
      rw [hL]
      exact coefficient_inheritedRequests_eq_zero old new marked _ _ (hz _)
    exact (congrArg (_ * ·) (Finset.prod_eq_zero (Finset.mem_univ k) (hzero (i k)))).trans (mul_zero _)

private theorem Item5CarryMark.coefficient_addressFamily_eq_zero_of_same
    {D : KernelChart} {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (s : Item5RemainderSlot) (old marked : Item5RemainderSlot → Item5AddressFamily)
    (hz : ∀ i, (marked s).coefficient i = 0)
    (i : (addressFamily (D := D) H H Γ Γ s old marked).Ix) :
    (addressFamily (D := D) H H Γ Γ s old marked).coefficient i = 0 := by
  rcases i with ⟨i, v⟩
  rcases i with k | (k | k)
  · exact (congrArg (((1 + KernelChart.z H)⁻¹ ^ (s.degree / 2)) * ·) (hz v)).trans (mul_zero _)
  · change item5ProductMark _ _ k * (old s).coefficient v = 0
    simp only [item5ProductMark, sub_self, mul_zero, zero_mul]
  · exact sub_self _

private theorem Item5CenteredAddress.coefficients_addressChildren_eq_zero_of_equal
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j) (hH : H = K)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hΓ : Γ = Γ')
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (hg : g = g')
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hz : ∀ s i, (marked s).coefficient i = 0) :
    ∀ v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix,
      (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).coefficient v = 0 := by
  subst K Γ' g'
  exact addr.coefficient_addressChildren_eq_zero_of_same H Γ mask g l x old new marked hz

private theorem Item5CarryMark.coefficients_addressFamily_eq_zero_of_equal
    {D : KernelChart} {j : ℕ} (H K : Hist j) (hH : H = K)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hΓ : Γ = Γ')
    (s : Item5RemainderSlot) (old marked : Item5RemainderSlot → Item5AddressFamily)
    (hz : ∀ i, (marked s).coefficient i = 0) :
    ∀ v : (addressFamily (D := D) H K Γ Γ' s old marked).Ix,
      (addressFamily (D := D) H K Γ Γ' s old marked).coefficient v = 0 := by
  subst K Γ'
  exact coefficient_addressFamily_eq_zero_of_same H Γ s old marked hz

private theorem coefficients_bind_eq_zero {I : Type}
    (window : Item5Cutoff → Finset I) (A : I → Item5AddressFamily)
    (hz : ∀ i v, (A i).coefficient v = 0) :
    ∀ v, (Item5AddressFamily.bind window A).coefficient v = 0 := by
  rintro ⟨i, v⟩
  exact hz i v

private theorem coefficients_scale_eq_zero (z : ℂ) (A : Item5AddressFamily)
    (hz : ∀ i, A.coefficient i = 0) :
    ∀ i, (A.scale z).coefficient i = 0 := fun i => (congrArg (z * ·) (hz i)).trans (mul_zero z)

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem coefficient_addressFieldChange_eq_zero_of_same
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (s : Item5RemainderSlot)
    (hh : (fun i : Fin (j + 1) => X.history i.val) = fun i => Y.history i.val)
    (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hz : ∀ p i, (marked p).coefficient i = 0)
    (i : (X.addressFieldChange Y j s old new marked).Ix) :
    (X.addressFieldChange Y j s old new marked).coefficient i = 0 := by
  let H : Hist j := fun i => X.history i.val
  let K : Hist j := fun i => Y.history i.val
  let C := Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j) s old marked
  have hC : ∀ v : C.Ix, C.coefficient v = 0 :=
    Item5CarryMark.coefficients_addressFamily_eq_zero_of_equal H K hh (X.source j) (Y.source j) hΓ
      s old marked (hz s)
  have hW : ∀ v : (X.addressFieldMarks Y j s old new marked).Ix,
      (X.addressFieldMarks Y j s old new marked).coefficient v = 0 := by
    unfold addressFieldMarks
    dsimp only
    apply coefficients_bind_eq_zero
    intro π
    apply coefficients_scale_eq_zero
    apply coefficients_bind_eq_zero
    intro a
    let p := s.exteriorProbe D π
    let l := fun k => p.slot.legs (Fin.cast a.1.external_eq k)
    let x := fun k => p.slot.positions (Fin.cast a.1.external_eq k)
    exact a.2.coefficients_addressChildren_eq_zero_of_equal H K hh (X.source j) (Y.source j) hΓ
      a.1.datum.mask (X.paired j).value (Y.paired j).value hg l x old new marked hz
  revert i
  unfold addressFieldChange
  apply coefficients_bind_eq_zero
  intro i
  cases i
  · exact hC
  · exact hW

/-- The predecessor of a chronological birth vanishes occurrencewise.
At each earlier shell the carry and selected-child requests vanish with
the earlier marked coefficient, and both covariance marks vanish because
their two complete centered matrices agree. -/
theorem coefficient_addressRemainderChange_eq_zero_at_birth
    (X Y : Item5PrimitivePrefix D) (t : ℕ) (s : Item5RemainderSlot)
    (i : ((X.replaceBefore Y t).addressRemainderChange (X.replaceBefore Y (t + 1)) t s).Ix) :
    ((X.replaceBefore Y t).addressRemainderChange (X.replaceBefore Y (t + 1)) t s).coefficient i = 0 := by
  let P := X.replaceBefore Y t
  let Q := X.replaceBefore Y (t + 1)
  change (P.addressRemainderChange Q t s).coefficient i = 0
  suffices h : ∀ k ≤ t, ∀ p v, (P.addressRemainderChange Q k p).coefficient v = 0 from h t le_rfl s i
  intro k hk
  induction k with
  | zero =>
    intro p
    rw [addressRemainderChange]
    intro v
    exact sub_self _
  | succ k ih =>
    intro p
    have hkt : k < t := hk
    have hh : (fun i : Fin (k + 1) => P.history i.val) = fun i => Q.history i.val := by
      funext i
      have hi : i.val < t := i.isLt.trans_le hk
      simp only [P, Q, replaceBefore, hi, (Nat.lt_succ_of_lt hi), ite_true]
    have hΓ : P.source k = Q.source k := by
      simp only [P, Q, replaceBefore, hkt, (Nat.lt_succ_of_lt hkt), ite_true]
    have hg : (P.paired k).value = (Q.paired k).value := by
      simp only [P, Q, replaceBefore, hkt, (Nat.lt_succ_of_lt hkt), ite_true]
    rw [addressRemainderChange]
    apply coefficients_bind_eq_zero
    intro i
    apply coefficients_scale_eq_zero
    exact P.coefficient_addressFieldChange_eq_zero_of_same Q k _ hh hΓ hg _ _ _
      (ih (Nat.le_of_succ_le hk))

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
