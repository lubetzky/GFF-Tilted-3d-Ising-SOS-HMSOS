-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorLocal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity

import Mathlib.Tactic

/-! # The tagged child at a Taylor placement -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Old-unit magnitudes at the original child positions. The inherited
mark comes from the preceding remainder. An untouched sibling also
carries its prescribed local term when its shell is selected. -/
noncomputable def inheritedTaylorChild (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (d : ℕ) (l : Fin d → JetLeg) (x : Fin d → Pt) : ENNReal :=
  let P := if i < k then Y else X
  let H : Hist j := fun u => P.history u.val
  let K := if i = k then X.addressRemainderChange Y j else P.addressRemainder j
  (K ⟨[], d, l, x⟩).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) +
    if i ≠ k ∧ keep [some j] then ‖(D.item5TaylorOldLocal H).value d l x‖ₑ else 0

/-- The old-unit mass keeps its value under a common field translation.
This permits re-anchoring at the Wick pivot of the actual child. -/
theorem inheritedTaylorChild_translate (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) (d : ℕ) (l : Fin d → JetLeg) (x : Fin d → Pt) (u : Pt) :
    X.inheritedTaylorChild Y j F τ keep k i d l (fun v => x v + u) =
      X.inheritedTaylorChild Y j F τ keep k i d l x := by
  unfold inheritedTaylorChild
  by_cases hi : i = k
  · simp only [hi, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
    exact X.addressRemainderChange_ordinary_recenter Y j F τ keep l x u
  · simp only [hi, ite_false]
    rw [(if i < k then Y else X).addressRemainder_ordinary_recenter j F τ keep l x u]
    split_ifs <;> simp only [item5_ordinaryEnorm_translate]

/-- The selected cutoff supplies exactly these old-unit magnitudes
times the common incoming divisor. The early and late children use
their original sides and their own tag predicates. -/
theorem ordinaryPinnedBranchInput_taylor_eq (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (hD : D.loc = .taylor) (hj : j ≠ 0) (hh : X.history j = Y.history j)
    (hζ : 1 + (X.history j).2 ≠ 0)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg)
    (y : Fin (a.words i).length → JetLeg × Pt) :
    let l := α ∘ (a.words i).get
    let d := (a.words i).length
    let s := infraredScale D.shell j
    let H : Hist j := fun u => X.history u.val
    X.ordinaryPinnedBranchInput Y j F κ τ keep a mask (fun _ => .regular) k i α y =
      ‖(1 + KernelChart.z H)⁻¹ ^ (d / 2)‖ₑ *
        (if mask i l then
          ENNReal.ofReal (s ^ jetWordOrder l *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y)))) *
            X.inheritedTaylorChild Y j F τ keep k i d l (Prod.snd ∘ y)
         else 0) := by
  intro l d s H
  let P := if i < k then Y else X
  let G : Hist j := fun u => P.history u.val
  let O := D.item5TaylorOldLocal G
  let z := item5CentresForChild a i α y
  have hx : (fun v => (z ((a.words i).get v)).2) = Prod.snd ∘ y := by
    funext v
    exact item5CentresForChild_word a i α y v
  have hl : (fun v => (z ((a.words i).get v)).1) = l := rfl
  have hG : 1 + KernelChart.z G = 1 + KernelChart.z H := by
    change 1 + (P.history j).2 = 1 + (X.history j).2
    by_cases h : i < k <;> simp only [P, h, ite_true, ite_false, hh]
  have hloc :
      (item5CenteredChild a mask
        ((Item5CenteredState.localState D).component G (P.source j) [] .regular) i z).2 =
      if mask i l then (1 + KernelChart.z H)⁻¹ ^ (d / 2) * O.value d l (Prod.snd ∘ y) else 0 := by
    unfold item5CenteredChild
    simp only [show ((Item5CenteredState.localState D).component G (P.source j) [] .regular).slope =
      none from rfl, hl, hx]
    rw [D.item5TaylorOldLocal_normalize G hj (hG.symm ▸ hζ) (P.source j) hD]
    simp only [JetKernel.normalize, hG, O, d]
  unfold ordinaryPinnedBranchInput
  change _ * X.ordinaryInheritedChildMass Y j F τ keep a mask
    (fun _ => .regular) k i z = _
  unfold ordinaryInheritedChildMass inheritedTaylorChild
  simp only [← show P = (if i < k then Y else X) from rfl,
    ← show G = (fun u : Fin (j + 1) => P.history u.val) from rfl,
    ← show O = D.item5TaylorOldLocal G from rfl, true_and, hl, hx, hloc]
  by_cases hi : i = k
  · by_cases hm : mask i l <;>
      simp only [hi, ne_eq, not_true_eq_false, false_and, ite_false, ite_true, add_zero,
        hm, zero_mul, mul_zero, d, s, H] <;> ac_rfl
  · by_cases hm : mask i l
    · simp only [hi, ne_eq, not_false_eq_true, true_and, ite_false, hm, ite_true, enorm_mul]
      by_cases hk : keep [some j] <;>
        simp [Item5AddressFamily.allSegmentsWeight, hk, d, s, H, mul_add] <;> ac_rfl
    · simp only [hi, hm, ite_false, enorm_zero, zero_mul, add_zero, mul_zero]

/-- Summing the old-unit row splits exactly into the joined predecessor
and its selected local kernel. In the marked child the latter is zero. -/
theorem inheritedTaylorChild_mass (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (k i : Fin r) :
    let s := infraredScale D.shell j
    let H : Hist j := fun u => (if i < k then Y else X).history u.val
    Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y j F τ keep k i
      (v.1 + 1) v.2.1 v.2.2.val) κ b s s =
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y j F τ keep k i) κ b s s +
        if i ≠ k ∧ keep [some j] then wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s else 0 := by
  intro s H
  unfold inheritedTaylorChild
  dsimp only
  rw [Item5OrdinaryRow.mass_add]
  congr 1
  by_cases h : i ≠ k ∧ keep [some j]
  · simpa only [h.1, h.2, ne_eq, not_false_eq_true, and_true, ite_true, Item5OrdinaryRow.read]
      using Item5OrdinaryRow.mass_read D.p (D.item5TaylorOldLocal H) κ b s
  · simp [h, Item5OrdinaryRow.mass]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
