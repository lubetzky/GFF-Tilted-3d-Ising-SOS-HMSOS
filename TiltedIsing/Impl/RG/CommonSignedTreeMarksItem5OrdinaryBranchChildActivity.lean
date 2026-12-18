-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchRegularActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMovedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryOnsiteActivity

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentRows
import Mathlib.Tactic

/-! # Charged complete-label slices of an inherited mixed sine branch -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actually chosen regular predecessor in the ordered child
telescope, with its original common cutoff and optional tag. -/
noncomputable def inheritedOrdinaryRegularRows (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (u : Item5OrdinaryRow) : ENNReal :=
  ((if i = k then X.addressRemainderChange Y j else
    (if i < k then Y else X).addressRemainder j) u.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Complete label slice before the incoming field normalizer. At the
selected child a nonregular component has zero inherited mass. -/
noncomputable def inheritedSineLabelSlice (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ τ R : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (c : Item5InputComponent)
    (n : ℕ) (l : Fin n → JetLeg) : ℝ :=
  if c = .regular then
    Item5OrdinaryRow.regularActivitySlice (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i)
      κ (infraredScale D.shell (j + 1)) n l
  else if i ≠ k ∧ keep [some (j + 1)] then
    Item5InputComponent.oldUnitLabelSlice D (fun u : Fin (j + 2) =>
      (if i < k then Y else X).history u.val) κ R c l
  else 0

private theorem centeredChild_coeff_eq_zero_of_not_mask
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (h : ¬mask i (Prod.fst ∘ z ∘ (a.words i).get)) :
    (item5CenteredChild a mask U i z).2 = 0 := by
  unfold item5CenteredChild
  have h' : ¬mask i (fun k => (z ((a.words i).get k)).1) := h
  split
  · simp only [h', ite_false]
  · split <;> simp only [h', false_and, ite_false]

private theorem ordinaryPinnedBranchInput_eq_zero_of_not_mask_or_nonregular_mark
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (α : Fin (q + q + n) → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt)
    (h : ¬mask i (α ∘ (a.words i).get) ∨ i = k ∧ c i ≠ .regular) :
    X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y = 0 := by
  let z := item5CentresForChild a i α y
  unfold ordinaryPinnedBranchInput ordinaryInheritedChildMass
  rcases h with hm | ⟨hi, hc⟩
  · have hn := centeredChild_coeff_eq_zero_of_not_mask a mask
      ((Item5CenteredState.localState D).component (j := j)
        (fun u => (if i < k then Y else X).history u.val)
        ((if i < k then Y else X).source j) [] (c i)) i z hm
    have hm' : ¬mask i (fun k => (z ((a.words i).get k)).1) := hm
    simp only [← show z = item5CentresForChild a i α y from rfl, hm', hn, and_false,
      ite_false, zero_mul, enorm_zero, add_zero, ite_self, mul_zero]
  · dsimp only
    rw [ite_eq_left hi]
    simp only [hc, false_and, ite_false, zero_mul, mul_zero]

/-- The complete-label branch input is summable at the fixed pivot of
each moved slope. Every nonregular component pays its actual local
coefficient and its shell tag. The sole regular input to the estimate
is finiteness of the earlier joined row at the same cutoff. -/
theorem ordinaryPinnedBranchInput_sine_activity_of_regularMass
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hD : D.loc = .sine)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hdeg : 2 ≤ (a.words i).length) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (hh : X.history (j + 1) = Y.history (j + 1)) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let L v := (item5CenteredChild a mask
      ((Item5CenteredState.localState D).component H (X.source (j + 1)) [] (c v))
      v (fun u => (α u, 0))).1
    let l := α ∘ (a.words i).get
    let p := wickSinePivot L pivot i
    let A (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then
        X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y.val else 0).toReal
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤ →
    Summable A ∧ (L i).elim 1 (fun _ => R) * (∑' y, A y) ≤
      ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ *
        (if mask i l then X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) _ l else 0) := by
  intro s H ζ L l p A hζ hmass
  have hzero (hz : ¬mask i l ∨ i = k ∧ c i ≠ .regular) :
      A = 0 := by
    funext y
    simp only [A, X.ordinaryPinnedBranchInput_eq_zero_of_not_mask_or_nonregular_mark
      Y (j + 1) F κ τ keep a mask c k i α y.val hz, ite_self, ENNReal.toReal_zero, Pi.zero_apply]
  by_cases hm : mask i l
  swap
  · rw [hzero (Or.inl hm), ite_eq_right hm]
    exact ⟨summable_zero, by simp⟩
  rw [ite_eq_left hm]
  by_cases hc : c i = .regular
  · have hL : L i = none := by simp only [L, hc, Item5CenteredState.component, item5CenteredChild]
    have hreg := X.ordinaryPinnedBranchInput_regularSine_activity Y (j + 1) hD
      (Nat.succ_ne_zero j) F κ τ b hb keep a mask c k i hc hdeg p α hmass
    refine ⟨hreg.1, ?_⟩
    rw [hL, Option.elim_none, one_mul, inheritedSineLabelSlice, ite_eq_left hc]
    exact hreg.2.le.trans_eq (by rw [ite_eq_left hm]; rfl)
  by_cases hi : i = k
  · rw [hzero (Or.inr ⟨hi, hc⟩)]
    refine ⟨summable_zero, ?_⟩
    rw [inheritedSineLabelSlice, ite_eq_right hc, ite_eq_right (fun h => h.1 hi)]
    simp
  have hkeep : (i ≠ k ∧ keep [some (j + 1)]) ↔ keep [some (j + 1)] :=
    and_iff_right hi
  let Q := if i < k then Y else X
  let G : Hist (j + 1) := fun u => Q.history u.val
  have hζG : 1 + KernelChart.z G = ζ := by
    change 1 + (Q.history (j + 1)).2 = 1 + (X.history (j + 1)).2
    by_cases h : i < k <;> simp only [Q, h, ite_true, ite_false, hh]
  have hOnsite (hq : c i = .quartic ∨ ∃ w, c i = .mass w) : Summable A ∧
      (L i).elim 1 (fun _ => R) * (∑' y, A y) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ *
        X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) _ l := by
    have hL : L i = none := by
      rcases hq with hq | ⟨w, hw⟩
      · simp only [L, hq, Item5CenteredState.component, item5CenteredChild]
      · simp only [L, hw, Item5CenteredState.component, item5CenteredChild]
    have hbound := X.ordinaryPinnedBranchInput_onsite_activity Y j F κ τ b R hb keep
      a mask c k i hi hq hdeg p α (hζG.symm ▸ hζ)
    have hsum := hbound.2
    change (∑' y, A y) ≤ ‖(1 + KernelChart.z G)⁻¹ ^ ((a.words i).length / 2)‖ *
      (if mask i l ∧ keep [some (j + 1)] then
        Item5InputComponent.oldUnitLabelSlice D G κ R (c i) l else 0) at hsum
    rw [hζG] at hsum
    refine ⟨hbound.1, ?_⟩
    rw [hL, Option.elim_none, one_mul, inheritedSineLabelSlice, ite_eq_right hc]
    simpa only [hm, hkeep, true_and, G, Q] using hsum
  have hSlope (w axis : Fin 2) (hkind : c i = .oldSlope w axis ∨ c i = .kinetic w axis) :
      Summable A ∧ (L i).elim 1 (fun _ => R) * (∑' y, A y) ≤
        ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ *
          X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) _ l := by
    have hlabels : (Prod.fst ∘ fun v => (α v, (0 : Pt))) = α := rfl
    have hL : L i = item5OrientedSlope a i α w axis := by
      rcases hkind with ho | hk
      · simp only [L, ho, Item5CenteredState.component, item5CenteredChild, hlabels]
        cases item5OrientedSlope a i α w axis <;> rfl
      · simp only [L, hk, Item5CenteredState.component, item5CenteredChild, hlabels]
        cases item5OrientedSlope a i α w axis <;> rfl
    have hs (d : ℕ) (f : Fin d → JetLeg) : 0 ≤
        Item5InputComponent.oldUnitLabelSlice D G κ R (c i) f := by
      rcases hkind with ho | hk
      · simp only [ho, Item5InputComponent.oldUnitLabelSlice]
        apply mul_nonneg hR
        unfold wickSineSlopeLabelSlice
        split_ifs <;> positivity
      · simp only [hk, Item5InputComponent.oldUnitLabelSlice]
        apply mul_nonneg hR
        unfold wickSineSlopeLabelSlice
        split_ifs <;> positivity
    cases hL' : item5OrientedSlope a i α w axis with
    | none =>
      have hv (y : Fin (a.words i).length → JetLeg × Pt) :
          X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y = 0 := by
        have he : Prod.fst ∘ item5CentresForChild a i α y = α := rfl
        unfold ordinaryPinnedBranchInput ordinaryInheritedChildMass
        rcases hkind with ho | hk
        · simp [hi, ho, Item5CenteredState.component, item5CenteredChild, he, hL']
        · simp [hi, hk, Item5CenteredState.component, item5CenteredChild, he, hL']
      have he : A = 0 := by funext y; simp only [A, hv, ite_self, ENNReal.toReal_zero, Pi.zero_apply]
      rw [he]
      refine ⟨summable_zero, ?_⟩
      simp only [Pi.zero_apply, tsum_zero, mul_zero, inheritedSineLabelSlice, hc, ite_false, hkeep]
      exact mul_nonneg (norm_nonneg _) (by
        by_cases ht : keep [some (j + 1)]
        · rw [ite_eq_left ht]
          exact hs _ _
        · rw [ite_eq_right ht])
    | some leaf =>
      have hp : p = leaf.fixed := by simp only [p, wickSinePivot, hL, hL', Option.elim_some]
      have hbound := X.ordinaryPinnedBranchInput_slope_activity_le_of_oriented Y j F κ τ R hR
        keep a mask c k i hi α w axis hkind leaf hL'
      have hn : (a.words i).length / 2 = 1 := by rw [leaf.length_eq]
      simp only [hL, hL', Option.elim_some, hn, pow_one, inheritedSineLabelSlice, hc, ite_false, hkeep]
      let Ap (p' : Fin (a.words i).length)
          (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p').2 = 0}) :=
        (if Prod.fst ∘ y.val = l then
          X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y.val else 0).toReal
      let J (p' : Fin (a.words i).length) :=
        Summable (Ap p') ∧ R * (∑' y, Ap p' y) ≤ ‖ζ⁻¹‖ *
          (if keep [some (j + 1)] then Item5InputComponent.oldUnitLabelSlice D G κ R (c i) l else 0)
      change J p
      have hJ : J leaf.fixed := by
        unfold J
        rw [← hζG]
        exact hbound
      exact hp.symm ▸ hJ
  have hcases : (c i = .quartic ∨ ∃ w, c i = .mass w) ∨
      ∃ w axis, c i = .oldSlope w axis ∨ c i = .kinetic w axis := by
    cases hci : c i with
    | regular => exact (hc hci).elim
    | mass w => exact Or.inl (Or.inr ⟨w, rfl⟩)
    | quartic => exact Or.inl (Or.inl rfl)
    | oldSlope w axis => exact Or.inr ⟨w, axis, Or.inl rfl⟩
    | kinetic w axis => exact Or.inr ⟨w, axis, Or.inr rfl⟩
  rcases hcases with hq | ⟨w, axis, hkind⟩
  · exact hOnsite hq
  · exact hSlope w axis hkind

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
