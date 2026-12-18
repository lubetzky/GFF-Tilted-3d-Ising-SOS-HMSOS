-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryCarryReserve

import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass

/-! # Fermion parity of the actual ordinary address masses -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5Local_prepared_ordinary_eq_zero_of_odd {D : KernelChart} {j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (r : Item5OrdinaryRow) (h : ¬ Even (r.1 + 1)) :
    (Item5CenteredState.localState D).prepared H Γ [] (r.1 + 1) r.2.1 r.2.2.val = 0 :=
  (D.input H ((Item5CenteredState.localState D).ordinaryInput H)).support
    (r.1 + 1) r.2.1 (fun hs => h hs.2.1) r.2.2.val

private theorem item5FieldColor_absurd_of_odd {n : ℕ} (hn : ¬ Even n)
    (i : Item5FieldColor n) : False :=
  hn (i.external_eq ▸ i.datum.external_even)

private theorem item5ProbeMass_eq_zero_of_odd (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (A : Item5OrdinaryRow → ENNReal) (r : Item5OrdinaryRow)
    (hr : ¬ Even (r.1 + 1)) (hA : A r = 0) :
    Item5OrdinaryTrimAddress.probeMass D F j A r = 0 := by
  rw [Item5OrdinaryTrimAddress.probeMass_eq, hA]
  have hzero (i : Item5OrdinaryRow) : r.read (i.correction D j) = 0 :=
    (i.correction D j).support _ _ (fun h => hr h.2.1) _
  simp only [ite_self, hzero, enorm_zero, zero_mul, Finset.sum_const_zero, zero_add]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem addressField_ordinary_cutoffMass_eq_zero_of_odd (X : Item5PrimitivePrefix D) (j : ℕ)
    (r : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (A : Item5RemainderSlot → Item5AddressFamily)
    (h : ¬ Even (r.1 + 1)) (hA : (A r.slot).cutoffMass F w = 0) :
    (X.addressField j r.slot A).cutoffMass F w = 0 := by
  rw [addressField, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_eq_zero
  intro i _
  cases i with
  | false =>
    rw [Item5CarryPart.addressFamily, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro i _
    cases i with
    | inl i =>
      simp only [Item5AddressFamily.cutoffMass_scale, hA, mul_zero]
    | inr i =>
      have hLocal := item5Local_prepared_ordinary_eq_zero_of_odd
        (D := D) (j := j) (fun i => X.history i.val) (X.source j) r h
      have hMass (A : Item5AddressFamily) (hzero : ∀ i, A.coefficient i = 0) :
          A.cutoffMass F w = 0 := by simp only [Item5AddressFamily.cutoffMass, hzero,
            enorm_zero, zero_mul, Finset.sum_const_zero]
      by_cases ht : r.slot.word = [] ∧ j ≠ 0
      · rw [ite_eq_left ht]
        exact hMass _ (fun _ => hLocal)
      · rw [ite_eq_right ht]
        exact hMass _ (fun _ => hLocal)
  | true =>
    rw [addressFieldRows, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro π _
    rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind,
      Finset.sum_eq_zero (fun i _ => (item5FieldColor_absurd_of_odd h i.1).elim), mul_zero]

/-- Odd ordinary rows have zero finite mass on the actual
unchanged occurrences, before any signed cancellation. -/
theorem addressRemainder_ordinary_cutoffMass_eq_zero_of_odd (X : Item5PrimitivePrefix D)
    (j : ℕ) (r : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (h : ¬ Even (r.1 + 1)) :
    (X.addressRemainder j r.slot).cutoffMass F w = 0 := by
  induction j with
  | zero =>
    have hzero : r.read X.ordinary = 0 :=
      X.ordinary.support _ _ (fun h' => h h'.2.1) _
    rw [addressRemainder]
    simp only [Item5OrdinaryRow.slot, Item5AddressFamily.cutoffMass,
      Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint,
      Item5AddressFamily.withEndpointLinks, Item5RemainderSlot.read, Item5CenteredState.remainder]
    change (∑ _i : Unit, ‖r.read X.ordinary‖ₑ * _) = 0
    simp [hzero]
  | succ j ih =>
    rw [addressRemainder_succ_ordinary_cutoffMass]
    exact item5ProbeMass_eq_zero_of_odd D F.1 j _ r h
      (X.addressField_ordinary_cutoffMass_eq_zero_of_odd j r F w _ h ih)

private theorem addressFieldChange_ordinary_cutoffMass_eq_zero_of_odd
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (r : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (A B C : Item5RemainderSlot → Item5AddressFamily)
    (h : ¬ Even (r.1 + 1)) (hA : (A r.slot).cutoffMass F w = 0)
    (hC : (C r.slot).cutoffMass F w = 0) :
    (X.addressFieldChange Y j r.slot A B C).cutoffMass F w = 0 := by
  rw [addressFieldChange, Item5AddressFamily.cutoffMass_bind]
  apply Finset.sum_eq_zero
  intro i _
  cases i with
  | false =>
    rw [Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro i _
    rcases i with i | i | i
    · simp only [Item5AddressFamily.cutoffMass_scale, hC, mul_zero]
    · simp only [Item5AddressFamily.cutoffMass_scale, hA, mul_zero]
    · have hx := item5Local_prepared_ordinary_eq_zero_of_odd
        (D := D) (j := j) (fun i => X.history i.val) (X.source j) r h
      have hy := item5Local_prepared_ordinary_eq_zero_of_odd
        (D := D) (j := j) (fun i => Y.history i.val) (Y.source j) r h
      dsimp only [Item5OrdinaryRow.slot]
      simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, hx, hy,
        sub_zero, enorm_zero, zero_mul, Finset.sum_const_zero]
  | true =>
    rw [addressFieldMarks, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro π _
    rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind,
      Finset.sum_eq_zero (fun i _ => (item5FieldColor_absurd_of_odd h i.1).elim), mul_zero]

/-- Odd ordinary rows also have zero mass for the actual marked
prefix, including ratio and local carry marks. -/
theorem addressRemainderChange_ordinary_cutoffMass_eq_zero_of_odd (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (r : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (h : ¬ Even (r.1 + 1)) :
    (X.addressRemainderChange Y j r.slot).cutoffMass F w = 0 := by
  induction j with
  | zero =>
    have hx : r.read X.ordinary = 0 :=
      X.ordinary.support _ _ (fun h' => h h'.2.1) _
    have hy : r.read Y.ordinary = 0 :=
      Y.ordinary.support _ _ (fun h' => h h'.2.1) _
    rw [addressRemainderChange]
    change (∑ _i : Unit, ‖r.read Y.ordinary - r.read X.ordinary‖ₑ * _) = 0
    simp [hx, hy]
  | succ j ih =>
    rw [addressRemainderChange_succ_ordinary_cutoffMass]
    exact item5ProbeMass_eq_zero_of_odd D F.1 j _ r h
      (X.addressFieldChange_ordinary_cutoffMass_eq_zero_of_odd Y j r F w _ _ _ h
        (X.addressRemainder_ordinary_cutoffMass_eq_zero_of_odd j r F w h) ih)

/-- The actual inherited ordinary difference at a positive shell keeps
the carry reserve with the endpoint tags and recorded segments on each
occurrence. The fixed trim has only the direct column on this
subfamily, so its general projection constant is needed only on births. -/
theorem addressRemainderChange_ordinary_inheritedCarry_mass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hv : D.sampler.Valid D.shell (j + 2)) (κ b : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 / 96) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let A (r : Item5OrdinaryRow) :=
      (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w
    let B (r : Item5OrdinaryRow) :=
      ((X.addressRemainderChange Y (j + 1) r.slot).scale
        ((1 + (Y.history (j + 1)).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w
    Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) B) κ b t t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * Item5OrdinaryRow.mass A κ b s s := by
  intro s t A B
  let ζ := 1 + (Y.history (j + 1)).2
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hA (r : Item5OrdinaryRow) (hr : A r ≠ 0) :
      Even (r.1 + 1) ∧ jetIrrelevantWord r.2.1 := by
    constructor
    · by_contra hn
      exact hr (X.addressRemainderChange_ordinary_cutoffMass_eq_zero_of_odd Y _ r F w hn)
    · by_contra hn
      exact hr (X.addressRemainderChange_succ_ordinary_relevant_zero Y j r hn F w)
  have hB (r : Item5OrdinaryRow) :
      B r = ‖ζ⁻¹ ^ ((r.1 + 1) / 2)‖ₑ * A r := Item5AddressFamily.cutoffMass_scale ..
  have hProbe (r : Item5OrdinaryRow) :
      Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) B r = B r := by
    rw [Item5OrdinaryTrimAddress.probeMass_eq]
    have hDirect : (if jetIrrelevantWord r.2.1 then B r else 0) = B r := by
      by_cases hir : jetIrrelevantWord r.2.1
      · exact ite_eq_left hir
      · rw [ite_eq_right hir, hB, show A r = 0 from by
          by_contra h
          exact hir (hA r h).2, mul_zero]
    have hLow : (∑ i ∈ Item5OrdinaryRow.window F.1 (j + 1),
        ‖r.read (i.correction D (j + 1))‖ₑ * B i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hir : jetIrrelevantWord i.2.1
      · have he := Item5OrdinaryTrimAddress.canonicalProbe_low_weight_eq_zero
          D F.1 (j + 1) (r.1 + 1) hv r.2.1 r.2.2.val i hi hir
        change r.read (i.correction D (j + 1)) = 0 at he
        rw [he, enorm_zero, zero_mul]
      · rw [hB, show A i = 0 from by
          by_contra h
          exact hir (hA i h).2, mul_zero, mul_zero]
    rw [hDirect, hLow, add_zero]
  rw [show Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) B = B from funext hProbe,
    show B = (fun r => ‖ζ⁻¹ ^ ((r.1 + 1) / 2)‖ₑ * A r) from funext hB, ht]
  exact Item5OrdinaryRow.mass_normalize_halve_le_of_support A ζ hz' κ b s hκ hb hs hA

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
