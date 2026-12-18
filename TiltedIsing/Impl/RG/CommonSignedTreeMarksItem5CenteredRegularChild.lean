-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredInherited

import Mathlib.Tactic

/-! # Recursive and local parts of the untouched siblings -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredState

open Classical

variable {D : KernelChart} {j : ℕ}

/-- Use only prescribed local data in the preparation. Actual endpoint
coefficients are kept in the separate recursive term, including at zero. -/
noncomputable def localState (D : KernelChart) : Item5CenteredState D :=
  ⟨JetKernel.zero D.p, fun _ _ _ _ => 0⟩

/-- The regular component is the recursive remainder times its incoming
normalizer plus the prescribed local part. This also splits the empty
word on a Taylor shell. On a positive sine shell the ordinary regular
component already consists of the remainder alone. -/
theorem component_regular_eq_remainder_add_local (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (V.component H Γ e .regular).regular n a x =
      (1 + KernelChart.z H)⁻¹ ^ (n / 2) * V.remainder e n a x +
        ((localState D).component H Γ e .regular).regular n a x := by
  cases e with
  | nil =>
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · simp only [component, h.1, and_true, true_and, ite_eq_left h.2, localState, remainder,
        JetKernel.normalize, JetKernel.zero, mul_zero, add_zero]
    · simp only [component, and_true, h, ite_false]
      by_cases hj : j = 0 <;>
        simp only [localState, remainder, prepared, KernelChart.sourceInput,
          ordinaryInput, KernelChart.input, hj, ite_true, ite_false, JetKernel.add, JetKernel.smul,
          JetKernel.normalize, JetKernel.zero] <;> ring
  | cons f fs =>
    have h : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ f :: fs = ([] : SourceWord)) := by simp
    simp only [component, ite_eq_right h, localState, remainder, prepared, KernelChart.sourceInput,
      sourceRGRawAdd, sourceRGRawNormalize, mul_zero, zero_add]

/-- Each nonregular component is a prescribed local occurrence.
Its evaluation is independent of either incoming remainder. -/
theorem component_eq_localState_of_ne_regular (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (c : Item5InputComponent)
    (hc : c ≠ .regular) :
    V.component H Γ e c = (localState D).component H Γ e c := by
  cases c with
  | regular => exact (hc rfl).elim
  | mass _ | oldSlope _ _ | kinetic _ _ | quartic => rfl

/-- On its original word and placement, an untouched regular child
expands into the recursive and local parts without changing its color mask. -/
theorem centeredChild_regular_eq_remainder_add_local (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    let l := fun k => (z ((d.words i).get k)).1
    let x := fun k => (z ((d.words i).get k)).2
    let N := (d.words i).length
    (item5CenteredChild d mask (V.component H Γ e .regular) i z).2 =
      (if mask i l then (1 + KernelChart.z H)⁻¹ ^ (N / 2) * V.remainder e N l x else 0) +
        (item5CenteredChild d mask ((localState D).component H Γ e .regular) i z).2 := by
  classical
  intro l x N
  have hslope (W : Item5CenteredState D) : (W.component H Γ e .regular).slope = none := rfl
  unfold item5CenteredChild
  simp only [hslope]
  change (if mask i l then (V.component H Γ e .regular).regular N l x else 0) =
    (if mask i l then (1 + KernelChart.z H)⁻¹ ^ (N / 2) * V.remainder e N l x else 0) +
      (if mask i l then ((localState D).component H Γ e .regular).regular N l x else 0)
  by_cases hm : mask i l
  · simp only [ite_eq_left hm]
    exact V.component_regular_eq_remainder_add_local H Γ e N l x
  · simp only [ite_eq_right hm, add_zero]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredState

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The endpoint switch changes only the earlier remainder of a regular
child. This is the initial chronological bucket, distinct from the
switch of shell zero's prescribed data. -/
theorem centeredInitial_regularChild_sub (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let B := X.replaceBefore Y 0
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => B.history i.val
    let V := X.centeredPrefix F j
    let W := B.centeredPrefix F j
    (W.component H' (B.source j) e .regular).regular n a x -
      (V.component H (X.source j) e .regular).regular n a x =
      (1 + (X.history j).2)⁻¹ ^ (n / 2) * (W.remainder e n a x - V.remainder e n a x) := by
  intro B H H' V W
  have hH : H (Fin.last j) = H' (Fin.last j) := by
    change X.history j = (if j < 0 then Y.history j else X.history j)
    rw [ite_eq_right (Nat.not_lt_zero j)]
  have hΓ : B.source j = X.source j := by
    change (if j < 0 then Y.source j else X.source j) = X.source j
    rw [ite_eq_right (Nat.not_lt_zero j)]
  rw [hΓ]
  exact V.regular_sub_of_same_local W H H' (X.source j) hH e n a x

/-- At the birth shell the earlier remainder is common. A regular-child
change splits into the change of its incoming normalizer on that
remainder and the change of the prescribed local part. -/
theorem centeredBirth_regularChild_sub (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let A := X.replaceBefore Y j
    let B := X.replaceBefore Y (j + 1)
    let H : Hist j := fun i => A.history i.val
    let H' : Hist j := fun i => B.history i.val
    let V := A.centeredPrefix F j
    let W := B.centeredPrefix F j
    let L := Item5CenteredState.localState D
    (W.component H' (B.source j) e .regular).regular n a x -
      (V.component H (A.source j) e .regular).regular n a x =
      ((1 + KernelChart.z H')⁻¹ ^ (n / 2) - (1 + KernelChart.z H)⁻¹ ^ (n / 2)) *
        (Y.centeredPrefix F j).remainder e n a x +
      ((L.component H' (B.source j) e .regular).regular n a x -
        (L.component H (A.source j) e .regular).regular n a x) := by
  intro A B H H' V W L
  have hv : V = Y.centeredPrefix F j := X.replaceBefore_centeredPrefix Y F (le_refl j)
  have hw : W = Y.centeredPrefix F j := X.replaceBefore_centeredPrefix Y F (Nat.le_succ j)
  rw [W.component_regular_eq_remainder_add_local, V.component_regular_eq_remainder_add_local, hv, hw]
  change _ = _ + (((Item5CenteredState.localState D).component H' (B.source j) e .regular).regular n a x -
    ((Item5CenteredState.localState D).component H (A.source j) e .regular).regular n a x)
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

