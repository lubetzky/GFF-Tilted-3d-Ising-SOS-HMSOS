-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
import Mathlib.Tactic

/-! # Absolute position of the marked endpoint in a lifted shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A complete lift of a quotient word is parametrized by one absolute
marked row, the ordinary pivot-relative rows, and one period for each
ordinary pivot. The marked pivot is already present in its absolute row
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpoint_absoluteLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (z : Fin N → JetLeg × Q[Γ])
    (base : Fin r → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2) :
    let x (i : Fin r) (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
    {w : Fin N → JetLeg × (ℤ × ℤ) // ∀ j, ((w j).1, ((w j).2 : Q[Γ])) = z j} ≃
      (((i : Fin r) → {y : Fin (a.words i).length → ℤ × ℤ //
        (i ≠ root → y (pivot i) = 0) ∧
          ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)}) ×
        {η : Fin r → Γ // η root = 0}) := by
  intro x
  let Y (i : Fin r) := {y : Fin (a.words i).length → ℤ × ℤ //
    (i ≠ root → y (pivot i) = 0) ∧
      ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)}
  let E := a.wordSlotsEquiv
  have hslot (i : Fin r) (j : Fin (a.words i).length) : E.symm ((a.words i).get j) = ⟨i, j⟩ :=
    E.symm_apply_apply ⟨i, j⟩
  let off (η : {η : Fin r → Γ // η root = 0}) (i : Fin r) :=
    if i = root then 0 else base i + (η.val i).val
  have hoff (η : {η : Fin r → Γ // η root = 0}) (i : Fin r) :
      (off η i : Q[Γ]) = if i = root then 0 else x i (pivot i) := by
    by_cases h : i = root
    · simp [off, h]
    · simp only [off, ite_eq_right h]
      rw [QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff _).mpr (η.val i).property, add_zero]
      exact hbase i
  let split (w : {w : Fin N → JetLeg × (ℤ × ℤ) // ∀ j, ((w j).1, ((w j).2 : Q[Γ])) = z j}) :
      (∀ i, Y i) × {η : Fin r → Γ // η root = 0} :=
    let u (i : Fin r) := (w.val ((a.words i).get (pivot i))).2
    ⟨(fun i => ⟨fun j => (w.val ((a.words i).get j)).2 - if i = root then 0 else u i,
        fun hi => by rw [ite_eq_right hi]; exact sub_self _,
        fun j => by
          dsimp only
          have hw (k : Fin N) : ((w.val k).2 : Q[Γ]) = (z k).2 :=
            congrArg Prod.snd (w.property k)
          rw [QuotientAddGroup.mk_sub, hw]
          by_cases hi : i = root
          · simp only [ite_eq_left hi, QuotientAddGroup.mk_zero, sub_zero, x]
          · simp only [ite_eq_right hi, u, hw, x]⟩),
      ⟨fun i => if h : i = root then 0 else ⟨u i - base i, QuotientAddGroup.eq_iff_sub_mem.mp
          ((congrArg Prod.snd (w.property _)).trans (hbase i).symm)⟩, by simp⟩⟩
  let join (p : (∀ i, Y i) × {η : Fin r → Γ // η root = 0}) :
      {w : Fin N → JetLeg × (ℤ × ℤ) // ∀ j, ((w j).1, ((w j).2 : Q[Γ])) = z j} :=
    ⟨fun j => ((z j).1, (p.1 (E.symm j).1).val (E.symm j).2 + off p.2 (E.symm j).1), fun j => by
      rcases hj : E.symm j with ⟨i, k⟩
      have hj' : (a.words i).get k = j := by
        change E ⟨i, k⟩ = j
        rw [← hj, E.apply_symm_apply]
      refine Prod.ext (by rfl) ?_
      dsimp only
      rw [hj]
      change (((p.1 i).val k + off p.2 i : ℤ × ℤ) : Q[Γ]) = (z j).2
      rw [QuotientAddGroup.mk_add, (p.1 i).property.2, hoff, sub_add_cancel]
      exact congrArg (fun j => (z j).2) hj'⟩
  have hjoin (p : (∀ i, Y i) × {η : Fin r → Γ // η root = 0})
      (i : Fin r) (j : Fin (a.words i).length) :
      (join p).val ((a.words i).get j) =
        ((z ((a.words i).get j)).1, (p.1 i).val j + off p.2 i) := by
    dsimp only [join]
    rw [hslot]
  refine { toFun := split, invFun := join, left_inv := ?_, right_inv := ?_ }
  · intro w
    apply Subtype.ext
    funext j
    rcases hj : E.symm j with ⟨i,k⟩
    have hj' : (a.words i).get k = j := by
      change E ⟨i,k⟩ = j
      rw [← hj, E.apply_symm_apply]
    rw [← hj', hjoin]
    refine Prod.ext (congrArg Prod.fst (w.property _)).symm ?_
    dsimp only [split, off]
    by_cases hi : i = root
    · simp [hi]
    · simp only [ite_eq_right hi, dite_eq_right hi, Subtype.coe_mk]
      abel
  · rintro ⟨y, η⟩
    have hcoord (i : Fin r) (j : Fin (a.words i).length) :
        ((join (y, η)).val ((a.words i).get j)).2 = (y i).val j + off η i :=
      congrArg Prod.snd (hjoin (y, η) i j)
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext j
      change ((join (y, η)).val ((a.words i).get j)).2 -
        (if i = root then 0 else ((join (y, η)).val ((a.words i).get (pivot i))).2) = (y i).val j
      rw [hcoord i j, hcoord i (pivot i)]
      by_cases hi : i = root
      · simp [off, hi]
      · simp only [ite_eq_right hi, (y i).property.1 hi, zero_add, add_sub_cancel_right]
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      dsimp only [split]
      by_cases hi : i = root
      · subst i
        simp [η.property]
      · simp only [dite_eq_right hi, Subtype.coe_mk, hcoord i (pivot i),
          (y i).property.1 hi, off, ite_eq_right hi, zero_add]
        abel

/-- Reconstruct an occurrence without translating the marked row. -/
theorem witnessEndpoint_absoluteLiftEquiv_symm_apply
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (z : Fin N → JetLeg × Q[Γ])
    (base : Fin r → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2) :
    let E := witnessEndpoint_absoluteLiftEquiv Γ a root pivot z base hbase
    let x (i : Fin r) (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
    ∀ (y : (i : Fin r) → {y : Fin (a.words i).length → ℤ × ℤ //
        (i ≠ root → y (pivot i) = 0) ∧
          ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)})
      (η : {η : Fin r → Γ // η root = 0}) (j : Fin N),
      (E.symm (y, η)).val j = ((z j).1, (y (a.owner j)).val (a.wordSlot j) +
        if a.owner j = root then 0 else base (a.owner j) + (η.val (a.owner j)).val) := by
  intro E x y η j
  have hh : a.wordSlotsEquiv.symm j = ⟨a.owner j, a.wordSlot j⟩ := by
    apply a.wordSlotsEquiv.injective
    exact (a.wordSlotsEquiv.apply_symm_apply j).trans (a.get_wordSlot j).symm
  change ((z j).1, (y (a.wordSlotsEquiv.symm j).1).val (a.wordSlotsEquiv.symm j).2 +
    if (a.wordSlotsEquiv.symm j).1 = root then 0 else
      base (a.wordSlotsEquiv.symm j).1 + (η.val (a.wordSlotsEquiv.symm j).1).val) = _
  rw [hh]

end TiltedIsing.Impl.Transfer
