-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAtoms

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # The birth shell of a centered covariance mark

Moving between adjacent chronological cursors leaves the pairing unchanged at
later shells. Such a shell propagates a marked child, and has no new line or
entry change. The sine slot orientation is fixed by the child component label.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_integratedEntry_self {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : item5IntegratedEntry B B i j = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ d => simp [item5IntegratedEntry, jetGramEntryMark]

/-- At equal centered matrices every tree-line and entry mark is zero,
even with different child coefficients. -/
theorem item5_wickMarkValue_same_pairing {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (u : h.1.val → ℝ) (C : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ)
    (i : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))) :
    item5WickMarkValue a h u C C K K' (.inr i) = 0 := by
  rcases i with i | ⟨i, j⟩
  · simp only [item5WickMarkValue, item5ProductMark, sub_self, mul_zero, zero_mul]
  · simp only [item5WickMarkValue, item5_integratedEntry_self, mul_zero]

/-- The slope tag is determined by the allocated component label, even
when the coefficient at that label is zero. -/
theorem Item5CenteredState.component_slopeTag_eq {D : KernelChart} {j : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (f : SourceWord) (c : Item5InputComponent) :
    (V.component H Γ f c).slope.map Prod.fst =
      (W.component H' Γ' f c).slope.map Prod.fst := by
  cases c <;> rfl

/-- The two tables induce identical signed centered matrices whenever
the primitive pairing and the component orientation agree. -/
theorem item5_centeredAtom_same_pairing {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (ho : ∀ i, (U i).slope.map Prod.fst = (U' i).slope.map Prod.fst)
    (i : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))) :
    item5CenteredAtom a h mask g g U U' z (.inr i) = 0 := by
  have he : (fun i => (item5CenteredChild a mask (U' i) i z).1) =
      fun i => (item5CenteredChild a mask (U i) i z).1 :=
    funext fun i => (item5_centeredChild_orientation_congr a mask (U i) (U' i) i z (ho i)).symm
  unfold item5CenteredAtom
  dsimp only
  rw [he]
  simp only [item5_wickMarkValue_same_pairing, integral_zero, mul_zero, zero_mul]

/-- For two adjacent chronological cursors, at each later shell the actual
complete label has zero line and entry atoms. The children come from the
simultaneous finite ordinary and sourced prefixes of the two cursors. -/
theorem Item5PrimitivePrefix.centeredCursor_covarianceAtom_zero {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (i : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))) :
    let A := X.replaceBefore Y t
    let B := X.replaceBefore Y (t + 1)
    let V := A.centeredPrefix F j
    let W := B.centeredPrefix F j
    item5CenteredAtom a h mask (A.paired j).value (B.paired j).value
      (fun i => V.component (j := j) (fun l => A.history l.val) (A.source j)
        (subword e owner i) (c i))
      (fun i => W.component (j := j) (fun l => B.history l.val) (B.source j)
        (subword e owner i) (c i)) z (.inr i) = 0 := by
  intro A B V W
  have hA : A.paired j = X.paired j := ite_eq_right (Nat.not_lt_of_ge ht.le)
  have hB : B.paired j = X.paired j := ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt ht))
  rw [hA, hB]
  exact item5_centeredAtom_same_pairing _ _ _ _ _ _ _ (fun _ =>
    Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _) _

/-- Prescribed ordinary local components never read the incoming
remainders. An inherited change of remainders leaves them unchanged. -/
theorem Item5CenteredState.component_eq_of_local {D : KernelChart} {j : ℕ}
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (f : SourceWord) (c : Item5InputComponent) (hc : c ≠ .regular)
    (hH : H (Fin.last j) = H' (Fin.last j)) :
    V.component H Γ f c = W.component H' Γ' f c := by
  cases c with
  | regular => exact (hc rfl).elim
  | mass _ | oldSlope _ _ | kinetic _ _ | quartic =>
    simp only [Item5CenteredState.component, KernelChart.z, hH]

/-- A selected child with the same coefficient on both sides contributes
zero, with all other children and the forest parameters held at their
prescribed values. -/
theorem item5_centeredAtom_child_zero {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) (hi : U i = U' i) :
    item5CenteredAtom a h mask g g' U U' z (.inl i) = 0 := by
  have hK : (item5CenteredChild a mask (U i) i z).2 =
      (item5CenteredChild a mask (U' i) i z).2 :=
    congrArg (fun K => (item5CenteredChild a mask K i z).2) hi
  simp only [item5CenteredAtom, item5WickMarkValue, item5ProductMark, hK,
    sub_self, mul_zero, zero_mul, integral_zero]

/-- A later chronological shell propagates its regular child atoms.
The explicitly split ordinary locals cannot be the inherited child. -/
theorem Item5PrimitivePrefix.centeredCursor_localChildAtom_zero {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (i : Fin (r + 1)) (hi : c i ≠ .regular) :
    let A := X.replaceBefore Y t
    let B := X.replaceBefore Y (t + 1)
    let V := A.centeredPrefix F j
    let W := B.centeredPrefix F j
    item5CenteredAtom a h mask (A.paired j).value (B.paired j).value
      (fun i => V.component (j := j) (fun l => A.history l.val) (A.source j)
        (subword e owner i) (c i))
      (fun i => W.component (j := j) (fun l => B.history l.val) (B.source j)
        (subword e owner i) (c i)) z (.inl i) = 0 := by
  intro A B V W
  have hA : A.history j = X.history j := ite_eq_right (Nat.not_lt_of_ge ht.le)
  have hB : B.history j = X.history j := ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt ht))
  apply item5_centeredAtom_child_zero
  exact V.component_eq_of_local W _ _ _ _ _ _ hi (hA.trans hB.symm)

end TiltedIsing.Impl.RG.Packet3
