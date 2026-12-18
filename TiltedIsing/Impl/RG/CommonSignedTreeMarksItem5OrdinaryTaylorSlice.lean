-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorChild

import Mathlib.Tactic

/-! # Anchored label activities of an actual Taylor child -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Complete-label activity in the old field units. The original
allocations of the tag and inherited mark determine the row. -/
noncomputable def inheritedTaylorLabelSlice (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (d : ℕ) (l : Fin d → JetLeg) : ℝ :=
  Item5OrdinaryRow.regularActivitySlice (fun v => X.inheritedTaylorChild Y j F τ keep k i
    (v.1 + 1) v.2.1 v.2.2.val) κ (infraredScale D.shell j) d l

/-- At its actual Wick pivot the Taylor child has a summable
complete-label slice, with the field normalizer outside the sum. -/
theorem ordinaryPinnedBranchInput_taylor_activity_of_mass
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hD : D.loc = .taylor) (hj : j ≠ 0)
    (hh : X.history j = Y.history j) (hζ : 1 + (X.history j).2 ≠ 0)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k i : Fin (r + 1)) (hd : 2 ≤ (a.words i).length)
    (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let d := (a.words i).length
    let l := α ∘ (a.words i).get
    let s := infraredScale D.shell j
    let H : Hist j := fun u => X.history u.val
    let A (v : Item5OrdinaryRow) := X.inheritedTaylorChild Y j F τ keep k i
      (v.1 + 1) v.2.1 v.2.2.val
    let W (y : {y : Fin d → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then
        X.ordinaryPinnedBranchInput Y j F κ τ keep a mask (fun _ => .regular) k i α y.val
       else 0).toReal
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      Summable W ∧ (∑' y, W y) =
        ‖(1 + KernelChart.z H)⁻¹ ^ (d / 2)‖ *
          (if mask i l then X.inheritedTaylorLabelSlice Y j F κ τ keep k i d l else 0) := by
  intro d l s H A W hA
  let R := ‖(1 + KernelChart.z H)⁻¹ ^ (d / 2)‖
  let B := X.inheritedTaylorChild Y j F τ keep k i
  let Q (y : {y : Fin d → JetLeg × Pt // (y p).2 = 0}) :=
    if Prod.fst ∘ y.val = l ∧ mask i l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        B d l (Prod.snd ∘ y.val)
    else 0
  have hW : W = fun y => R * (Q y).toReal := by
    funext y
    unfold W Q
    rw [X.ordinaryPinnedBranchInput_taylor_eq Y j hD hj hh hζ F κ τ keep a mask k i α y.val]
    change (if Prod.fst ∘ y.val = l then ‖(1 + KernelChart.z H)⁻¹ ^ (d / 2)‖ₑ *
      (if mask i l then ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        B d l (Prod.snd ∘ y.val) else 0) else 0).toReal = _
    by_cases he : Prod.fst ∘ y.val = l <;> by_cases hm : mask i l <;>
      simp only [he, hm, true_and, false_and, ite_true, ite_false, ENNReal.toReal_zero,
        ENNReal.toReal_mul, toReal_enorm, mul_zero, R, B]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hslice (degree : ℕ) (hdegree : 2 ≤ degree) (f : Fin degree → JetLeg)
      (pivot : Fin degree) (keepLabel : (Fin degree → JetLeg) → Prop) :
      let Q' (y : {y : Fin degree → JetLeg × Pt // (y pivot).2 = 0}) :=
        if Prod.fst ∘ y.val = f ∧ keepLabel f then
          ENNReal.ofReal (s ^ jetWordOrder f *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            B degree f (Prod.snd ∘ y.val)
        else 0
      (∑' y, Q' y) < ⊤ ∧ (∑' y, (Q' y).toReal) =
        if keepLabel f then X.inheritedTaylorLabelSlice Y j F κ τ keep k i degree f else 0 := by
    obtain ⟨v, rfl⟩ : ∃ v, degree = v + 2 := ⟨degree - 2, by omega⟩
    intro Q'
    have hp := Item5OrdinaryRow.pinned_slice_eq_of_recenter (B (v + 2))
      (fun l x u => X.inheritedTaylorChild_translate Y j F τ keep k i (v + 2) l x u)
      κ s pivot f keepLabel
    change (∑' y, Q' y) = if keepLabel f then Item5OrdinaryRow.slice A κ s f else 0 at hp
    have hfin : (∑' y, Q' y) < ⊤ := by
      rw [hp]
      split_ifs
      · exact Item5OrdinaryRow.slice_lt_top_of_mass_lt_top A hb hs hA (Nat.succ_ne_zero v) f
      · exact ENNReal.zero_lt_top
    refine ⟨hfin, ?_⟩
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin.ne), hp]
    by_cases hf : keepLabel f <;> simp only [hf, ite_true, ite_false, ENNReal.toReal_zero,
      inheritedTaylorLabelSlice, Item5OrdinaryRow.regularActivitySlice, A, s]
  obtain ⟨hfin, hsum⟩ := hslice d hd l p (mask i)
  rw [hW, tsum_mul_left, hsum]
  exact ⟨(ENNReal.summable_toReal hfin.ne).mul_left R, rfl⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
