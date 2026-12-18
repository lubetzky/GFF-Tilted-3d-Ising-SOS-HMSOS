-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChildFactor

import Mathlib.Tactic

/-! # Descent from a complete centered address

After the birth shell each complete atom either vanishes or reads one
earlier coefficient at a prescribed address. This transport is linear in the
selected earlier remainder, including when a sibling or the mark is zero.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A coefficient query in the ordinary or positive remainder. The empty
allocated word reads the ordinary kernel. -/
structure Item5RemainderSlot where
  word : SourceWord
  degree : ℕ
  legs : Fin degree → JetLeg
  positions : Fin degree → Pt

/-- Read the coefficient on its original ordered word and placements. -/
def Item5RemainderSlot.read {D : KernelChart} (q : Item5RemainderSlot)
    (V : Item5CenteredState D) : ℂ :=
  V.remainder q.word q.degree q.legs q.positions

namespace Item5CenteredAddress

variable {D : KernelChart} {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- The child word and its coordinates are obtained from the original
allocation and the original occurrence slots. -/
def childSlot (l : Fin n → JetLeg) (x : Fin n → Pt)
    (v : Item5CenteredAddress a e) (i : Fin (r + 1)) : Item5RemainderSlot :=
  let pos := jetKernelOneStepOccurrences v.2.2.1 l x
  ⟨subword e v.1 i, (a.words i).length, (fun k => (pos ((a.words i).get k)).1),
    fun k => (pos ((a.words i).get k)).2⟩

/-- The actual value at one address in the chronological cursor. -/
noncomputable def cursorCoefficient (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (t j : ℕ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a e) : ℂ :=
  let A := X.replaceBefore Y t
  let B := X.replaceBefore Y (t + 1)
  let V := A.centeredPrefix F j
  let W := B.centeredPrefix F j
  v.coefficient mask (A.paired j).value (B.paired j).value
    (fun f _ => V.component (j := j) (fun k => A.history k.val) (A.source j) f)
    (fun f _ => W.component (j := j) (fun k => B.history k.val) (B.source j) f) l x

/-- The inherited coefficient has a continuation exactly at a regular
child that passes its color mask. Its factor retains the original
factorials and the integrated unchanged Wick factors. -/
noncomputable def descent (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (t j : ℕ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a e) :
    Option (Item5RemainderSlot × ℂ) :=
  match v.2.2.2.2 with
  | .inr _ => none
  | .inl i =>
    let slot := v.childSlot l x i
    if v.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
      let A := X.replaceBefore Y t
      let B := X.replaceBefore Y (t + 1)
      let U k := (A.centeredPrefix F j).component (j := j)
        (fun α => A.history α.val) (A.source j) (subword e v.1 k) (v.2.2.2.1 k (Finset.mem_univ k))
      let U' k := (B.centeredPrefix F j).component (j := j)
        (fun α => B.history α.val) (B.source j) (subword e v.1 k) (v.2.2.2.1 k (Finset.mem_univ k))
      let pos := jetKernelOneStepOccurrences v.2.2.1 l x
      some (slot, (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepDatumNormalization a *
        (∏ k, ((subword e v.1 k).length.factorial : ℂ)) *
        item5CenteredChildContext a v.2.1 mask (A.paired j).value U U' pos i *
        (1 + (X.history j).2)⁻¹ ^ (slot.degree / 2))
    else none

/-- Every complete address at a strictly later shell evaluates by this
single recursive descent. The right side reads the earlier remainders before
any absolute value is taken. -/
theorem cursorCoefficient_eq_descent
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a e) :
    v.cursorCoefficient X Y F t j mask l x =
      match v.descent X Y F t j mask l x with
      | none => 0
      | some (slot, c) =>
        c * (slot.read ((X.replaceBefore Y (t + 1)).centeredPrefix F j) -
          slot.read ((X.replaceBefore Y t).centeredPrefix F j)) := by
  rcases v with ⟨owner, h, z, c, i | mark⟩
  · simp only [descent, cursorCoefficient, coefficient]
    let pos := jetKernelOneStepOccurrences z l x
    let comp k := c k (Finset.mem_univ k)
    by_cases hc : comp i = .regular
    · rw [X.centeredCursor_childAtom_eq_inherited Y F ht a h mask e owner comp pos i hc]
      by_cases hm : mask i (fun k => (pos ((a.words i).get k)).1)
      · simp only [childSlot, Item5RemainderSlot.read, comp, pos, hc, hm, true_and,
          ite_true, mul_assoc]
      · simp only [childSlot, comp, pos, hc, hm, and_false, ite_false, mul_zero]
    · rw [X.centeredCursor_localChildAtom_zero Y F ht a h mask e owner comp pos i hc]
      simp [comp, hc]
  · simp only [descent, cursorCoefficient, coefficient]
    rw [X.centeredCursor_covarianceAtom_zero Y F ht a h mask e owner
      (fun k => c k (Finset.mem_univ k)) (jetKernelOneStepOccurrences z l x) mark, mul_zero]

/-- Replacing the selected inherited coefficient by an addressed signed
sum distributes the single centered parent coefficient over that sum. -/
theorem cursorCoefficient_hasSum_of_descent
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a e)
    (slot : Item5RemainderSlot) (c : ℂ)
    (hd : v.descent X Y F t j mask l x = some (slot, c))
    {I : Type*} (term : I → ℂ)
    (hs : HasSum term (slot.read ((X.replaceBefore Y (t + 1)).centeredPrefix F j) -
      slot.read ((X.replaceBefore Y t).centeredPrefix F j))) :
    HasSum (fun i => c * term i) (v.cursorCoefficient X Y F t j mask l x) := by
  rw [v.cursorCoefficient_eq_descent X Y F ht mask l x, hd]
  exact hs.mul_left c

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
