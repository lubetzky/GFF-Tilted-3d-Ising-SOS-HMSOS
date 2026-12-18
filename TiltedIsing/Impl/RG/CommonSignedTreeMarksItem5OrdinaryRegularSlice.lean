-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import Mathlib.Tactic

/-! # Summable spatial slices of regular children on the common cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem ordinaryPinnedBranchInput_regularSine_eq
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hD : D.loc = .sine) (hj : j ≠ 0)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hc : c i = .regular)
    (α : Fin (q + q + n) → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt) :
    let s := infraredScale D.shell j
    let P := if i < k then Y else X
    let l := α ∘ (a.words i).get
    let K := if i = k then X.addressRemainderChange Y j else P.addressRemainder j
    let H : Hist j := fun u => X.history u.val
    let R := ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2)‖ₑ
    ordinaryPinnedBranchInput X Y j F κ τ keep a mask c k i α y =
      R * (if mask i l then
        ENNReal.ofReal (s ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y)))) *
        (K ⟨[], (a.words i).length, l, Prod.snd ∘ y⟩).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ keep)
      else 0) := by
  intro s P l K H R
  let z := item5CentresForChild a i α y
  have hx : (fun v => (z ((a.words i).get v)).2) = Prod.snd ∘ y := by
    funext v
    exact item5CentresForChild_word a i α y v
  have hl : (fun v => (z ((a.words i).get v)).1) = l := rfl
  let G : Hist j := fun u => P.history u.val
  have hzero :
      (item5CenteredChild a mask ((Item5CenteredState.localState D).component G (P.source j) []
        .regular) i z).2 = 0 := by
    unfold item5CenteredChild
    simp only [Item5CenteredState.component, hD, and_true, true_and, ite_eq_left hj,
      Item5CenteredState.localState, JetKernel.normalize, JetKernel.zero, mul_zero, ite_self]
  change _ = R * _
  unfold ordinaryPinnedBranchInput
  change _ * X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z = _
  unfold ordinaryInheritedChildMass
  have hzero' :
      (item5CenteredChild a mask ((Item5CenteredState.localState D).component
        (fun u : Fin (j + 1) => (if i < k then Y else X).history u.val)
        ((if i < k then Y else X).source j) [] .regular) i z).2 = 0 := hzero
  simp only [hc, true_and, hx, hl, hzero', enorm_zero, zero_mul, zero_add]
  by_cases hi : i = k <;> by_cases hm : mask i l <;>
    simp only [hi, hm, ite_true, ite_false, K, R, P, H, s, l, zero_mul, mul_zero] <;> ac_rfl

/-- The complete-label pinned sum of a regular child in a positive
sine branch is exactly its normalized predecessor slice. The induction
input is the corresponding joined mass on the same cutoff. -/
theorem ordinaryPinnedBranchInput_regularSine_summable
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hD : D.loc = .sine) (hj : j ≠ 0)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hc : c i = .regular)
    (hdeg : 2 ≤ (a.words i).length) (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell j
    let P := if i < k then Y else X
    let K := if i = k then X.addressRemainderChange Y j else P.addressRemainder j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (u : Item5OrdinaryRow) := (K u.slot).cutoffMass F w
    let H : Hist j := fun u => X.history u.val
    let R := ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2)‖
    let l := α ∘ (a.words i).get
    let W (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
      (if (Prod.fst ∘ y.val) = l then ordinaryPinnedBranchInput X Y j F κ τ keep a mask c k i α y.val
        else 0).toReal
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      Summable W ∧ (∑' y, W y) =
        R * (if mask i l then
          ∑' x : {x : Fin (a.words i).length → Pt // x p = 0},
            ENNReal.ofReal (s ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
              (K ⟨[], _, l, x.val⟩).cutoffMass F w
        else 0).toReal := by
  intro s P K w A H R l W hmass
  let Q (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
    if (Prod.fst ∘ y.val) = l ∧ mask i l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        (K ⟨[], _, l, Prod.snd ∘ y.val⟩).cutoffMass F w
    else 0
  have he : W = fun y => R * (Q y).toReal := by
    funext y
    unfold W Q
    rw [ordinaryPinnedBranchInput_regularSine_eq X Y j hD hj F κ τ keep a mask c k i hc α y.val]
    by_cases hl : Prod.fst ∘ y.val = l <;> by_cases hm : mask i l <;>
      simp only [hl, hm, true_and, false_and, ite_true, ite_false, ENNReal.toReal_zero,
        mul_zero, ENNReal.toReal_mul, toReal_enorm, R, H, P, K, w, s, l]
  let V (x : {x : Fin (a.words i).length → Pt // x p = 0}) :=
    ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
      (K ⟨[], _, l, x.val⟩).cutoffMass F w
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrec (f : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) (t : Pt) :
      (K ⟨[], _, f, fun v => x v + t⟩).cutoffMass F w = (K ⟨[], _, f, x⟩).cutoffMass F w := by
    by_cases h : i = k
    · simpa only [K, h, ite_true] using X.addressRemainderChange_ordinary_recenter Y j F τ keep f x t
    · simpa only [K, h, ite_false] using P.addressRemainder_ordinary_recenter j F τ keep f x t
  have hrec' (e : ℕ) (he : (a.words i).length = e)
      (f : Fin e → JetLeg) (x : Fin e → Pt) (t : Pt) :
      (K ⟨[], _, f, fun v => x v + t⟩).cutoffMass F w = (K ⟨[], _, f, x⟩).cutoffMass F w := by
    subst e
    exact hrec f x t
  have hfinite : (∑' y, Q y) < ⊤ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show (a.words i).length ≠ 0 by omega)
    have hd₀ : d ≠ 0 := by omega
    have h (e : ℕ) (hd : e = d + 1) (lp : Fin e → JetLeg) (pin : Fin e)
        (m : (Fin e → JetLeg) → Prop) :
        (∑' y : {y : Fin e → JetLeg × Pt // (y pin).2 = 0},
          if (Prod.fst ∘ y.val) = lp ∧ m lp then
            ENNReal.ofReal (s ^ jetWordOrder lp *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
              (K ⟨[], e, lp, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) < ⊤ := by
      subst e
      apply lt_of_le_of_lt _ (Item5OrdinaryRow.slice_lt_top_of_mass_lt_top A hb hs hmass hd₀ lp)
      change (∑' y : {y : Fin (d + 1) → JetLeg × Pt // (y pin).2 = 0},
        if (fun k => (y.val k).1) = lp ∧ m lp then
          ENNReal.ofReal (s ^ jetWordOrder lp *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
            (K ⟨[], _, lp, fun k => (y.val k).2⟩).cutoffMass F w
        else 0) ≤ _
      rw [Item5OrdinaryRow.pinned_slice_eq_of_recenter
        (fun f x => (K ⟨[], d + 1, f, x⟩).cutoffMass F w)
        (hrec' _ hd) κ s pin lp m]
      split_ifs <;> first | exact le_rfl | exact zero_le
    exact h _ hd l p (mask i)
  have hQ : Summable (fun y => (Q y).toReal) := ENNReal.summable_toReal hfinite.ne
  have hQsum : (∑' y, Q y) = if mask i l then ∑' x, V x else 0 := by
    let e : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0} ≃
        ((Fin (a.words i).length → JetLeg) × {x : Fin (a.words i).length → Pt // x p = 0}) :=
      { toFun := fun y => (Prod.fst ∘ y.val, ⟨Prod.snd ∘ y.val, y.property⟩)
        invFun := fun u => ⟨fun v => (u.1 v, u.2.val v), u.2.property⟩
        left_inv := fun y => Subtype.ext (funext fun v => Prod.eta (y.val v))
        right_inv := fun u => rfl }
    rw [← e.symm.tsum_eq Q, ENNReal.tsum_prod']
    by_cases hm : mask i l
    · rw [ite_eq_left hm, tsum_eq_single l]
      · exact tsum_congr (fun _ => ite_eq_left ⟨rfl, hm⟩)
      · intro f hf
        have heq (x : {x : Fin (a.words i).length → Pt // x p = 0}) :
            Q (e.symm (f, x)) = 0 := ite_eq_right fun h => hf h.1
        simp only [heq, tsum_zero]
    · rw [ite_eq_right hm]
      have heq (f : Fin (a.words i).length → JetLeg)
          (x : {x : Fin (a.words i).length → Pt // x p = 0}) :
          Q (e.symm (f, x)) = 0 := ite_eq_right fun h => hm h.2
      simp only [heq, tsum_zero]
  rw [he, tsum_mul_left, ← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfinite.ne), hQsum]
  exact ⟨hQ.mul_left R, rfl⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
