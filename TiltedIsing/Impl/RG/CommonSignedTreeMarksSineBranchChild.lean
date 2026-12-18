-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressContraction
import Mathlib.Tactic

/-! # Independent child components for a signed sine branch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- A component of one child occurrence. The three slope parameters are
the original flavor, displacement axis and complex coefficient. -/
abbrev SineBranchChild (p : Fin 2 → ℝ × ℝ) :=
  JetKernel p ⊕ ((Fin 2 × Fin 2) × ℂ)

@[expose] noncomputable def SineBranchChild.kernel {p} : SineBranchChild p → JetKernel p
  | .inl K => K
  | .inr (wa, c) => (sineSlope p wa.1 wa.2).smul c

@[expose] def SineBranchChild.slope {p} : SineBranchChild p → Option ((Fin 2 × Fin 2) × ℂ)
  | .inl _ => none
  | .inr v => some v

@[expose] def SineBranchChild.isSlope {p} : SineBranchChild p → Bool
  | .inl _ => false
  | .inr _ => true

@[expose] noncomputable def SineBranchChild.labelBudget {p} (C : SineBranchChild p)
    (κ s : ℝ) {n : ℕ} (l : Fin n → JetLeg) : ℝ :=
  match C with
  | .inl K => wickChildLabelBudget K κ s l
  | .inr (wa, c) => wickSineSlopeLabelSlice wa.1 c l

/-- Displacements are charged only for the signed sine components. -/
@[expose] noncomputable def SineBranchChild.chargedSlice {p} (C : SineBranchChild p)
    (κ s radius : ℝ) {n : ℕ} (l : Fin n → JetLeg) : ℝ :=
  (if C.isSlope then radius else 1) * C.labelBudget κ s l

theorem SineBranchChild.chargedSlice_nonneg {p} (C : SineBranchChild p)
    (κ s radius : ℝ) (hr : 0 ≤ radius) {n : ℕ} (l : Fin n → JetLeg) :
    0 ≤ C.chargedSlice κ s radius l := by
  rcases C with K | ⟨wa, c⟩
  · exact mul_nonneg zero_le_one (wickChildLabelBudget_nonneg K κ s l)
  · change 0 ≤ radius * wickSineSlopeLabelSlice wa.1 c l
    apply mul_nonneg hr
    unfold wickSineSlopeLabelSlice
    split_ifs <;> positivity

/-- Finiteness of an ordinary child's joined mass. A slope uses its
literal finite-support kernel for summability at the fixed shell. -/
@[expose] def SineBranchChild.FiniteAt {p} (C : SineBranchChild p) (κ b s : ℝ) : Prop :=
  match C with
  | .inl K => wickJoinedNormAt K κ b s < ⊤
  | .inr _ => True

theorem SineBranchChild.kernel_finiteAt {p} (C : SineBranchChild p) {κ b s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hC : C.FiniteAt κ b s) :
    C.kernel.FiniteAt κ b s := by
  rcases C with K | ⟨wa, c⟩
  · exact (wickNormAt_le_joinedNormAt K κ b s hκ hs.le).trans_lt hC
  · change ((sineSlope p wa.1 wa.2).smul c).normAt κ b s < ⊤
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt p wa.1 wa.2 κ b s)

/-- A row can independently use any of its original slope occurrences or
a distinguished prescribed slope. At each nonzero complete label the
connected history chooses the moving contracted leg of each such occurrence. -/
theorem sineBranchChild_orient_of_ne_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (C : Fin (r + 1) → SineBranchChild p) (s : ℝ) (α : Fin (q + q + n) → JetLeg)
    (x : Fin (q + q + n) → Pt)
    (hprod : jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (C i).kernel.rescaleJets s))
        (fun i => (α i, x i)) ≠ 0) :
    ∃ L : (i : Fin (r + 1)) → Option (WickSineLeaf d i),
      ∀ i, (L i).map (fun l => ((l.flavor, l.axis), l.coefficient)) = (C i).slope ∧
        ∀ l, L i = some l →
          (C i).kernel = (sineSlope p l.flavor l.axis).smul l.coefficient ∧
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast l.length_eq.symm (l.order k)))) =
            jetQuadraticWord l.flavor JetMultiIndex.zero := by
  have hi (i : Fin (r + 1)) : ∃ L : Option (WickSineLeaf d i),
      L.map (fun l => ((l.flavor, l.axis), l.coefficient)) = (C i).slope ∧
        ∀ l, L = some l →
          (C i).kernel = (sineSlope p l.flavor l.axis).smul l.coefficient ∧
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast l.length_eq.symm (l.order k)))) =
            jetQuadraticWord l.flavor JetMultiIndex.zero := by
    cases he : C i with
    | inl K => exact ⟨none, rfl, fun _ hn => nomatch hn⟩
    | inr v =>
      obtain ⟨wa, c⟩ := v
      have hK : (C i).kernel = (sineSlope p wa.1 wa.2).smul c := by rw [he]; rfl
      obtain ⟨leaf, hw, ha, hc, ht⟩ := wickHistory_exists_sineLeaf_of_inputProduct_ne_zero
        d h mask (fun i => (C i).kernel) s (fun i => (α i, x i)) i wa c hK hprod
      refine ⟨some leaf, by simp [SineBranchChild.slope, hw, ha, hc], ?_⟩
      intro l hl
      cases hl
      exact ⟨by rw [hw, ha, hc]; rfl, ht⟩
  choose L hL using hi
  exact ⟨L, hL⟩

private theorem branchChild_pinned_of_joined {p}
    (K : JetKernel p) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hK : wickJoinedNormAt K κ b s < ⊤)
    {n : ℕ} (hn : 2 ≤ n) (pivot : Fin n) (mask : (Fin n → JetLeg) → Prop) (l : Fin n → JetLeg) :
    let F (y : {y : Fin n → JetLeg × Pt // (y pivot).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖if mask (fun k => (y.val k).1) ∧ (fun k => (y.val k).1) = l then
          (K.rescaleJets s).value n (fun k => (y.val k).1) (fun k => (y.val k).2)
          else 0‖
    Summable F ∧ (∑' y, F y) ≤ wickChildLabelBudget K κ s l := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have hfin := wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs hK n l
      obtain ⟨hF, he⟩ := wickChildPinnedLabel_summable_of_slice_lt_top K κ s pivot mask l hfin
      refine ⟨hF, ?_⟩
      rw [he]
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg

/-- The centered child sum keeps a signed slope in its coefficient slice.
Its moving slot has already been assigned to a line or residual entry. -/
theorem sineBranchChild_centeredMass_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (C : Fin (r + 1) → SineBranchChild p) (i : Fin (r + 1))
    (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s) (hC : (C i).FiniteAt κ b s)
    (pivot : Fin (d.words i).length) (hn : 2 ≤ (d.words i).length)
    (L : Option (WickSineLeaf d i)) (α : Fin (q + q + n) → JetLeg)
    (hL : L.map (fun l => ((l.flavor, l.axis), l.coefficient)) = (C i).slope)
    (hα : ∀ l, L = some l →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast l.length_eq.symm (l.order k)))) =
        jetQuadraticWord l.flavor JetMultiIndex.zero) :
    let K (i : Fin (r + 1)) := (C i).kernel
    let mask' := wickCompleteLabelMask d mask α
    let l k := α ((d.words i).get k)
    let F (y : {y : Fin (d.words i).length → JetLeg × Pt //
        (y (L.elim pivot WickSineLeaf.fixed)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖wickSineCenteredInput s mask' K L pivot y‖
    Summable F ∧ (∑' y, F y) ≤ (C i).labelBudget κ s l := by
  intro K mask' l F
  cases h : C i with
  | inl J =>
    rw [h] at hL
    cases L with
    | some leaf => cases hL
    | none =>
      have hKi : K i = J := by
        change (C i).kernel = J
        rw [h]
        rfl
      have hJ : wickJoinedNormAt J κ b s < ⊤ := by
        simpa only [h, SineBranchChild.FiniteAt] using hC
      simpa only [F, SineBranchChild.labelBudget, Option.elim_none, wickSineCenteredInput,
        jetKernelOneStepMaskedInput, mask', wickCompleteLabelMask,
        show wickCompleteLabelsEquiv d α i = l from rfl, hKi] using
        branchChild_pinned_of_joined J κ b s hb hs hJ hn pivot (mask i) l
  | inr v =>
    obtain ⟨wa, c⟩ := v
    rw [h] at hL
    cases L with
    | none => cases hL
    | some leaf =>
      have he : ((leaf.flavor, leaf.axis), leaf.coefficient) = (wa, c) := Option.some.inj hL
      have hw : leaf.flavor = wa.1 := congrArg (fun v : (Fin 2 × Fin 2) × ℂ => v.1.1) he
      have hc : leaf.coefficient = c := congrArg Prod.snd he
      change Summable F ∧ (∑' y, F y) ≤ wickSineSlopeLabelSlice wa.1 c l
      rw [← hw, ← hc]
      exact wickSineCenteredInput_slice_bound_of_some d s κ hs.le mask' K i leaf pivot l
        (hα leaf rfl)

end TiltedIsing.Impl.RG.Packet3
