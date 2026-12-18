-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth

import Mathlib.Tactic

/-! # The recursive coefficient read at a marked regular child

The empty allocation reads the ordinary remainder. The other allocations
read their positive remainders, with each repeated source slot preserved.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- At zero this is the actual endpoint. At positive shells this is the
coefficient retained by the fixed trim of the incoming centered state. -/
def remainder (V : Item5CenteredState D) : SourceWord → Raw
  | [] => V.ordinary.value
  | e :: es => V.source (e, es)

/-- At fixed current normalized locals, the difference of the prepared
inputs is the normalized difference of their corresponding remainders. -/
theorem prepared_sub_of_same_local (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hloc : H (Fin.last j) = H' (Fin.last j))
    (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    W.prepared H' Γ e n l x - V.prepared H Γ e n l x =
      (1 + KernelChart.z H)⁻¹ ^ (n / 2) *
        (W.remainder e n l x - V.remainder e n l x) := by
  have hz : KernelChart.z H = KernelChart.z H' := congrArg Prod.snd hloc
  cases e with
  | nil =>
    by_cases hj : j = 0
    <;> simp only [prepared, KernelChart.sourceInput, KernelChart.input,
      ordinaryInput, KernelChart.oldLocal, remainder, hloc, hz, hj, ite_true, ite_false,
      JetKernel.normalize, JetKernel.add, JetKernel.smul]
    <;> ring
  | cons e es =>
    simp only [prepared, KernelChart.sourceInput, remainder, sourceRGRawAdd,
      sourceRGRawNormalize, hz]
    ring

/-- The regular component of the centered evaluator has the same inherited
difference on the plain chart and on the split sine chart. In the split
sine empty word the ordinary remainder is already isolated. -/
theorem regular_sub_of_same_local (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hloc : H (Fin.last j) = H' (Fin.last j))
    (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (W.component H' Γ e .regular).regular n l x -
      (V.component H Γ e .regular).regular n l x =
      (1 + KernelChart.z H)⁻¹ ^ (n / 2) *
        (W.remainder e n l x - V.remainder e n l x) := by
  classical
  by_cases hsplit : D.loc = .sine ∧ j ≠ 0 ∧ e = []
  · obtain ⟨hchart, hj, rfl⟩ := hsplit
    have hz : KernelChart.z H = KernelChart.z H' := congrArg Prod.snd hloc
    simp only [component, hchart, remainder, JetKernel.normalize, hz, mul_sub]
    have h : True ∧ j ≠ 0 ∧ True := ⟨trivial, hj, trivial⟩
    rw [ite_eq_left h, ite_eq_left h]
  · simp only [component, hsplit, ite_false]
    exact V.prepared_sub_of_same_local W H H' Γ hloc e n l x

end Item5CenteredState

/-- At each later shell the actual chronological regular-child coefficient
change reads the normalized recursive remainder at the same allocated word. -/
theorem Item5PrimitivePrefix.centeredCursor_regularChild_sub {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let A := X.replaceBefore Y t
    let B := X.replaceBefore Y (t + 1)
    let V := A.centeredPrefix F j
    let W := B.centeredPrefix F j
    (W.component (j := j) (fun i => B.history i.val) (B.source j) e .regular).regular n l x -
      (V.component (j := j) (fun i => A.history i.val) (A.source j) e .regular).regular n l x =
      (1 + (X.history j).2)⁻¹ ^ (n / 2) *
        (W.remainder e n l x - V.remainder e n l x) := by
  intro A B V W
  have hA : A.history j = X.history j := ite_eq_right (Nat.not_lt_of_ge ht.le)
  have hB : B.history j = X.history j := ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt ht))
  have hΓA : A.source j = X.source j := ite_eq_right (Nat.not_lt_of_ge ht.le)
  have hΓB : B.source j = X.source j := ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt ht))
  rw [hΓA, hΓB]
  have hloc : (fun i : Fin (j + 1) => A.history i.val) (Fin.last j) =
      (fun i : Fin (j + 1) => B.history i.val) (Fin.last j) := hA.trans hB.symm
  have hz : KernelChart.z (fun i : Fin (j + 1) => A.history i.val) = (X.history j).2 :=
    congrArg Prod.snd hA
  exact (V.regular_sub_of_same_local W _ _ (X.source j) hloc e n l x).trans
    (by rw [hz])

end TiltedIsing.Impl.RG.Packet3
