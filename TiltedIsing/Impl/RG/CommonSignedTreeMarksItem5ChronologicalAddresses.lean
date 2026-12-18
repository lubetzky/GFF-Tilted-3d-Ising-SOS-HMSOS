-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointInputChange
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFiniteChange

import Mathlib.Tactic

/-! # Birth shells in the simultaneous finite prefix -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- A consecutive chronological switch agrees on all earlier prepared
coefficients, including the children allocated the empty word. -/
theorem jointFiniteInput_cursor_eq_of_lt (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {j t : ℕ} (h : j < t) :
    (X.replaceBefore Y (t + 1)).jointFiniteInput F j =
      (X.replaceBefore Y t).jointFiniteInput F j := by
  rw [X.replaceBefore_jointFiniteInput Y F (by omega),
    X.replaceBefore_jointFiniteInput Y F h]

/-- At the birth shell the inherited positive child is identical in
both consecutive prefixes. The changed local injection only acts on
a singleton allocated word, and the ratio marks act on the same
inherited coefficient. -/
theorem jointFiniteInput_cursor_cons_birth (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (t : ℕ) (e : CoefficientRgEdge) (es : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let old := X.replaceBefore Y t
    let new := X.replaceBefore Y (t + 1)
    new.jointFiniteInput F t (e :: es) n a x - old.jointFiniteInput F t (e :: es) n a x =
      (∑ i : Fin (n / 2), item5ProductMark (fun _ => (1 + (X.history t).2)⁻¹)
        (fun _ => (1 + (Y.history t).2)⁻¹) i) * Y.jointFiniteSource F t (e, es) n a x +
      (if t ≠ 0 ∧ es = [] then
        sourceLocal e (Y.source t e) n a x - sourceLocal e (X.source t e) n a x else 0) := by
  intro old new
  have h := old.jointFiniteInput_cons_sub new F t e es n a x
  have h₀ : old.jointFiniteSource F t = Y.jointFiniteSource F t :=
    X.replaceBefore_jointFiniteSource Y F le_rfl
  have h₁ : new.jointFiniteSource F t = Y.jointFiniteSource F t :=
    X.replaceBefore_jointFiniteSource Y F (Nat.le_succ t)
  simp only [h₀, h₁, sub_self, mul_zero, zero_add] at h
  simpa only [old, new, replaceBefore, lt_self_iff_false, Nat.lt_succ_self, ite_true, ite_false] using h

/-- The ordinary contraction immediately before the birth shell has
already been switched. Only the prescribed local insertion at the
birth shell changes the incoming ordinary state. -/
theorem jointFiniteOrdinary_cursor_birth_succ (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (t : ℕ) :
    let old := X.replaceBefore Y (t + 1)
    let new := X.replaceBefore Y (t + 2)
    sourceRGRawSub (new.jointFiniteOrdinary F (t + 1)).value
        (old.jointFiniteOrdinary F (t + 1)).value =
      sourceRGRawSub
        (D.oldLocal (j := t + 1) (fun i => Y.history i.val)).value
        (D.oldLocal (j := t + 1) (fun i => old.history i.val)).value := by
  intro old new
  have hO : old.jointFiniteOrdinary F t = Y.jointFiniteOrdinary F t :=
    X.replaceBefore_jointFiniteOrdinary Y F (Nat.lt_succ_self t)
  have hN : new.jointFiniteOrdinary F (t + 1) = Y.jointFiniteOrdinary F (t + 1) :=
    X.replaceBefore_jointFiniteOrdinary Y F (Nat.lt_succ_self (t + 1))
  have hhist : (fun i : Fin (t + 1) => old.history i.val) = fun i => Y.history i.val := by
    funext i
    exact ite_eq_left i.isLt
  have hp : old.paired t = Y.paired t := ite_eq_left (Nat.lt_succ_self t)
  rw [hN]
  simp only [jointFiniteOrdinary, hhist, hO, hp]
  funext n a x
  simp only [sourceRGRawSub, JetKernel.add, add_sub_add_right_eq_sub]

/-- At any strictly later shell the pair and the normalizing histories
agree. The positive child replacement has only its inherited term. -/
theorem jointFiniteInput_cursor_cons_inherited (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {t j : ℕ} (h : t < j)
    (e : CoefficientRgEdge) (es : SourceWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let old := X.replaceBefore Y t
    let new := X.replaceBefore Y (t + 1)
    new.jointFiniteInput F j (e :: es) n a x - old.jointFiniteInput F j (e :: es) n a x =
      (1 + (X.history j).2)⁻¹ ^ (n / 2) *
      (new.jointFiniteSource F j (e, es) n a x - old.jointFiniteSource F j (e, es) n a x) := by
  intro old new
  have hx : ¬ j < t := by omega
  have hy : ¬ j < t + 1 := by omega
  have hg := old.jointFiniteInput_cons_sub new F j e es n a x
  have ho : old.history j = X.history j := ite_eq_right hx
  have hn : new.history j = X.history j := ite_eq_right hy
  have hs₀ : old.source j = X.source j := ite_eq_right hx
  have hs₁ : new.source j = X.source j := ite_eq_right hy
  simpa only [ho, hn, hs₀, hs₁, ← item5_product_sub_eq, sub_self, zero_mul, add_zero,
    ite_self] using hg

/-- At any strictly later shell an ordinary child can only carry
the inherited difference. Its unchanged quartic and kinetic terms
cancel before taking the norm. -/
theorem jointFiniteInput_cursor_nil_inherited (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {t j : ℕ} (h : t < j)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let old := X.replaceBefore Y t
    let new := X.replaceBefore Y (t + 1)
    new.jointFiniteInput F j [] n a x - old.jointFiniteInput F j [] n a x =
      (1 + (X.history j).2)⁻¹ ^ (n / 2) *
      ((new.jointFiniteOrdinary F j).value n a x - (old.jointFiniteOrdinary F j).value n a x) := by
  intro old new
  have hx : ¬ j < t := by omega
  have hy : ¬ j < t + 1 := by omega
  have ho : old.history j = X.history j := ite_eq_right hx
  have hn : new.history j = X.history j := ite_eq_right hy
  have hg := old.jointFiniteInput_nil_sub new F j n a x
  simp only [ho, hn, sub_self, sub_zero, zero_mul, add_zero, ← item5_product_sub_eq] at hg
  exact hg

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
