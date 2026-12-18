-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSlopeSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponents
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim

import TiltedIsing.Impl.RG.RenormalizedTreeFields
import Mathlib.Tactic

/-! # Child slice budgets of the incoming sine components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- A dimensionless local mass has the same bound in the joined norm.
Its spatial support is contained in the quadratic sector. -/
theorem wickJoinedNormAt_jetLocalMass_le (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (c : ℂ)
    (κ b s : ℝ) (hs : 0 < s) :
    wickJoinedNormAt (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * c)) κ b s ≤
      ENNReal.ofReal (b ^ 2 * ‖c‖) := by
  refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ b s hs.le ?_).trans
    (jetLocalMass_normAt_le p w c κ b s hs)
  intro n hn a x
  have hne : n ≠ 2 := by omega
  simp [jetLocalQuadratic, JetKernel.onsite, hne]

/-- The local quartic also has its ordinary dimensionless bound in the
joined norm, at the same spatial rate. -/
theorem wickJoinedNormAt_jetLocalQuartic_le (p : Fin 2 → ℝ × ℝ) (c : ℂ)
    (κ b s : ℝ) (hs : 0 < s) :
    wickJoinedNormAt (jetLocalQuartic p c) κ b s ≤ ENNReal.ofReal (b ^ 4 * ‖c‖) := by
  refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ b s hs.le ?_).trans
    (jetLocalQuartic_normAt_le p c κ b s hs)
  intro n hn a x
  have hne : n ≠ 4 := by omega
  simp [jetLocalQuartic, JetKernel.onsite, hne]

/-- All ordinary components of the actual old-unit input have finite
joined mass. A slope is charged through its signed displacement
and coefficient slice instead. -/
theorem KernelChart.sineInputComponent_joinedNormAt_of_none
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b s : ℝ) (hs : 0 < s)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (h : D.sineInputSlopeComponent H R i u = none) :
    wickJoinedNormAt (D.sineInputComponent H R i u) κ b s < ⊤ := by
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  rcases i with _ | _ | _ | i
  · exact (wickJoinedNormAt_jetLocalQuartic_le D.p ((1 + z) ^ 2 * c.2.2)
      κ b s hs).trans_lt ENNReal.ofReal_lt_top
  · cases h
  · rcases u with w | wa
    · let K := jetLocalQuadratic D.p w JetMultiIndex.zero
        ((infraredScale D.shell (j + 1) : ℂ) * c.1 w)
      change wickJoinedNormAt K κ b s < ⊤
      refine (wickJoinedNormAt_le_normAt_of_degree_le_four K κ b s hs.le ?_).trans_lt
        ((jetLocalQuadratic_normAt_le D.p _ _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top)
      intro n hn a x
      have hne : n ≠ 2 := by omega
      simp [K, jetLocalQuadratic, JetKernel.onsite, hne]
    · cases h
  · exact hR i

/-- The ordinary complete-label mass at an arbitrary input degree.
The empty word has no pinned field. -/
@[expose] noncomputable def wickChildLabelBudget {p}
    (K : JetKernel p) (κ s : ℝ) : {n : ℕ} → (Fin n → JetLeg) → ℝ
  | 0, _ => 0
  | _ + 1, l => (wickChildLabelSlice K κ s l).toReal

/-- The ordinary label budget is a nonnegative real mass. -/
theorem wickChildLabelBudget_nonneg {p} (K : JetKernel p) (κ s : ℝ) {n : ℕ}
    (l : Fin n → JetLeg) : 0 ≤ wickChildLabelBudget K κ s l := by
  cases n with
  | zero => exact le_rfl
  | succ _ => exact ENNReal.toReal_nonneg

private theorem wickChildLabelBudget_pinned_of_joined {p}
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

/-- The history-independent child budget at an original input label.
For ordinary children use their actual pinned spatial slice. For a
slope use only its coefficient on the two admissible orientations. -/
@[expose] noncomputable def KernelChart.sineComponentLabelBudget
    (D : KernelChart) {j n : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ s : ℝ) (l : Fin n → JetLeg) : ℝ :=
  match D.sineInputSlopeComponent H R i u with
  | none => wickChildLabelBudget (D.sineInputComponent H R i u) κ s l
  | some (a, c) => wickSineSlopeLabelSlice a.1 c l

/-- The complete-label sum of the slope slice spends at most the two
orientations of the incoming old-unit coefficient. -/
theorem KernelChart.sineComponentLabelBudget_sum_of_some
    (D : KernelChart) {j n : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ s : ℝ) (a : Fin 2 × Fin 2) (c : ℂ)
    (h : D.sineInputSlopeComponent H R i u = some (a, c)) :
    (∑ l : Fin n → JetLeg, D.sineComponentLabelBudget H R i u κ s l) ≤ 2 * ‖c‖ := by
  simp only [KernelChart.sineComponentLabelBudget, h]
  exact wickSineSlopeLabelSlice_sum_le _ _ _

/-- At a complete word, independently of the history, each supported
component has the prescribed slice bound in the centered child sum. -/
theorem KernelChart.sineComponentLabelBudget_centered_of_joined
    (D : KernelChart) {j r q n : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
    (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
    (pivot : Fin (d.words i).length) (hn : 2 ≤ (d.words i).length)
    (L : Option (WickSineLeaf d i)) (α : Fin (q + q + n) → JetLeg)
    (hL : L.map (fun leaf => ((leaf.flavor, leaf.axis), leaf.coefficient)) =
      D.sineInputSlopeComponent H R (a i) (u i))
    (hα : ∀ leaf, L = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let K (i : Fin (r + 1)) := D.sineInputComponent H R (a i) (u i)
    let mask' := wickCompleteLabelMask d mask α
    let l k := α ((d.words i).get k)
    let F (y : {y : Fin (d.words i).length → JetLeg × Pt //
        (y (L.elim pivot WickSineLeaf.fixed)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖wickSineCenteredInput s mask' K L pivot y‖
    Summable F ∧ (∑' y, F y) ≤ D.sineComponentLabelBudget H R (a i) (u i) κ s l := by
  intro K mask' l F
  cases L with
  | none =>
    have he : D.sineInputSlopeComponent H R (a i) (u i) = none := hL.symm
    have hKi := D.sineInputComponent_joinedNormAt_of_none H R κ b s hs hR (a i) (u i) he
    rw [KernelChart.sineComponentLabelBudget, he]
    have hl : wickCompleteLabelsEquiv d α i = l := rfl
    simpa only [F, Option.elim_none, wickSineCenteredInput, jetKernelOneStepMaskedInput,
      mask', wickCompleteLabelMask, hl] using
      wickChildLabelBudget_pinned_of_joined (K i) κ b s hb hs hKi hn pivot (mask i) l
  | some leaf =>
    have he : D.sineInputSlopeComponent H R (a i) (u i) =
        some ((leaf.flavor, leaf.axis), leaf.coefficient) := hL.symm
    rw [KernelChart.sineComponentLabelBudget, he]
    exact wickSineCenteredInput_slice_bound_of_some d s κ hs.le mask' K i leaf pivot l
      (hα leaf rfl)

end TiltedIsing.Impl.RG.Packet3
