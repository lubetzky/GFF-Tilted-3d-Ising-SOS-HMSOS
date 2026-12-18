-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchRelative

import Mathlib.Tactic

/-! # Initial ordinary complete-label activities -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The complete-label activity of the actual initial ordinary remainder. -/
noncomputable def ordinaryInitialLabelSlice (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (d : ℕ) (l : Fin d → JetLeg) : ℝ :=
  Item5OrdinaryRow.regularActivitySlice (fun v => (X.addressRemainder 0 v.slot).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)) κ (infraredScale D.shell 0) d l

/-- The initial ordinary sibling contributes the complete masked
label activity after recentering at the Wick pivot. -/
theorem ordinaryPinnedBranchInput_initial_activity_of_mass
    (X : Item5PrimitivePrefix D) (hz₀ : (X.history 0).2 = 0)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k i : Fin (r + 1)) (hik : i ≠ k) (hd : 2 ≤ (a.words i).length)
    (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let d := (a.words i).length
    let l := α ∘ (a.words i).get
    let s := infraredScale D.shell 0
    let A (v : Item5OrdinaryRow) := (X.addressRemainder 0 v.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)
    let W (y : {y : Fin d → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then
        X.ordinaryPinnedBranchInput X 0 F κ τ keep a mask (fun _ => .regular) k i α y.val
       else 0).toReal
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      Summable W ∧ (∑' y, W y) =
        if mask i l then X.ordinaryInitialLabelSlice F κ τ keep d l else 0 := by
  intro d l s A W hA
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let B (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    (X.addressRemainder 0 ⟨[], n, l, x⟩).cutoffMass F w
  let Q (y : {y : Fin d → JetLeg × Pt // (y p).2 = 0}) :=
    if Prod.fst ∘ y.val = l ∧ mask i l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        B d l (Prod.snd ∘ y.val)
    else 0
  have hW : W = fun y => (Q y).toReal := by
    funext y
    unfold W Q ordinaryPinnedBranchInput
    dsimp only
    rw [X.ordinaryInheritedChildMass_initial_diagonal_eq hz₀ a mask k i hik]
    have hpos : (fun v => (item5CentresForChild a i α y.val ((a.words i).get v)).2) =
        Prod.snd ∘ y.val := funext (item5CentresForChild_word a i α y.val)
    change (if Prod.fst ∘ y.val = l then _ *
      (if mask i l then B d l (fun v => (item5CentresForChild a i α y.val ((a.words i).get v)).2)
      else 0) else 0).toReal = _
    rw [hpos]
    by_cases he : Prod.fst ∘ y.val = l <;> by_cases hm : mask i l <;>
      simp only [he, hm, true_and, false_and, ite_true, ite_false, mul_zero, l, s]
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
        if keepLabel f then X.ordinaryInitialLabelSlice F κ τ keep degree f else 0 := by
    obtain ⟨v, rfl⟩ : ∃ v, degree = v + 2 := ⟨degree - 2, by omega⟩
    intro Q'
    have hp := Item5OrdinaryRow.pinned_slice_eq_of_recenter (B (v + 2))
      (fun l x u => X.addressRemainder_ordinary_recenter 0 F τ keep l x u) κ s pivot f keepLabel
    change (∑' y, Q' y) = if keepLabel f then Item5OrdinaryRow.slice A κ s f else 0 at hp
    have hfin : (∑' y, Q' y) < ⊤ := by
      rw [hp]
      split_ifs
      · exact Item5OrdinaryRow.slice_lt_top_of_mass_lt_top A hb hs hA (Nat.succ_ne_zero v) f
      · exact ENNReal.zero_lt_top
    refine ⟨hfin, ?_⟩
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin.ne), hp]
    by_cases hf : keepLabel f <;> simp only [hf, ite_true, ite_false, ENNReal.toReal_zero,
      ordinaryInitialLabelSlice, Item5OrdinaryRow.regularActivitySlice, A, s]
  obtain ⟨hfin, hsum⟩ := hslice d hd l p (mask i)
  rw [hW]
  exact ⟨ENNReal.summable_toReal hfin.ne, hsum⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
