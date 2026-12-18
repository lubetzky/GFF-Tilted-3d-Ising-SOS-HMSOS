-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalBranchTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import Mathlib.Tactic

/-! # The actual distinguished local child of a sine branching root -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Keep the literal ordinary components and separately record any slope. -/
@[expose] noncomputable def KernelChart.sineOrdinaryBranchChild
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents a) : SineBranchChild D.p :=
  match D.sineInputSlopeComponent H R a u with
  | none => .inl (D.sineInputComponent H R a u)
  | some v => .inr v

theorem KernelChart.sineOrdinaryBranchChild_kernel
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents a) :
    (D.sineOrdinaryBranchChild H R a u).kernel = D.sineInputComponent H R a u := by
  unfold KernelChart.sineOrdinaryBranchChild
  split
  · rfl
  · next v hv =>
    exact (D.sineInputComponent_eq_sineSlope_of_some H R a u v.1 v.2 hv).symm

theorem KernelChart.sineOrdinaryBranchChild_finiteAt_of_joined
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents a)
    {κ b s : ℝ} (hs : 0 < s) (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) :
    (D.sineOrdinaryBranchChild H R a u).FiniteAt κ b s := by
  unfold KernelChart.sineOrdinaryBranchChild
  split
  · next he => exact D.sineInputComponent_joinedNormAt_of_none H R κ b s hs hR a u he
  · trivial

theorem KernelChart.sineOrdinaryBranchChild_activity
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents a) (κ b s radius : ℝ) :
    wickSineLabelActivity b s
      (fun _ => (D.sineOrdinaryBranchChild H R a u).chargedSlice κ s radius) =
      D.sineInputActivity H R a u κ b s radius := by
  unfold KernelChart.sineOrdinaryBranchChild KernelChart.sineInputActivity
    KernelChart.sineComponentLabelBudget
  cases h : D.sineInputSlopeComponent H R a u with
  | none => rfl
  | some v => obtain ⟨wa, c⟩ := v; rfl

/-- The marked occurrence has one component. The signed slope stays in the
same Wick displacement calculation as the ordinary slopes. -/
@[expose] noncomputable def KernelChart.sineLocalBranchChild
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ) :
    SineBranchChild D.p :=
  match m with
  | .slope w a => .inr ((w, a), c)
  | .mass _ | .quartic => .inl (D.sineLocalMarkKernel H m c)

theorem KernelChart.sineLocalBranchChild_kernel
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ) :
    (D.sineLocalBranchChild H m c).kernel = D.sineLocalMarkKernel H m c := by
  cases m <;> rfl

theorem KernelChart.sineLocalBranchChild_finiteAt
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ)
    (κ b : ℝ) :
    (D.sineLocalBranchChild H m c).FiniteAt κ b (infraredScale D.shell (j + 1)) := by
  have hs : 0 < infraredScale D.shell (j + 1) := div_pos D.shell.dStar.property (by positivity)
  cases m with
  | mass w => exact (wickJoinedNormAt_jetLocalMass_le D.p w c κ b _ hs).trans_lt ENNReal.ofReal_lt_top
  | slope _ _ => trivial
  | quartic =>
    exact (wickJoinedNormAt_jetLocalQuartic_le D.p _ κ b _ hs).trans_lt ENNReal.ofReal_lt_top

/-- Dimensionless activity of a prescribed coordinate direction. -/
@[expose] noncomputable def KernelChart.sineLocalMarkActivity
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ)
    (b M : ℝ) : ℝ :=
  match m with
  | .mass _ => b ^ 2 * ‖c‖
  | .slope _ _ => M * b ^ 2 * ‖c‖
  | .quartic => b ^ 4 * ‖(1 + KernelChart.z H) ^ 2 * c‖

theorem KernelChart.sineLocalMarkActivity_nonneg
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ)
    (b M : ℝ) (hM : 0 ≤ M) : 0 ≤ D.sineLocalMarkActivity H m c b M := by
  cases m <;> unfold KernelChart.sineLocalMarkActivity <;> positivity

theorem KernelChart.sineLocalBranchChild_activity_le
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ)
    (κ b radius M : ℝ) (hb : 0 < b) (hr : 0 ≤ radius)
    (hR : radius ≤ M * infraredScale D.shell (j + 1)) :
    let s := infraredScale D.shell (j + 1)
    wickSineLabelActivity b s (fun _ => (D.sineLocalBranchChild H m c).chargedSlice κ s radius) ≤
      ENNReal.ofReal (D.sineLocalMarkActivity H m c b M) := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  cases m with
  | mass w =>
    change wickSineLabelActivity b s (fun _ => 1 * wickChildLabelBudget
      (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c)) κ s) ≤ _
    simp only [one_mul]
    have h := wickJoinedNormAt_jetLocalMass_le D.p w c κ b s hs
    rw [wickSineLabelActivity_child_eq_joinedNormAt_of_finite _ _ _ _ hb hs
      (h.trans_lt ENNReal.ofReal_lt_top)]
    exact h
  | slope w a =>
    refine (wickSineLabelActivity_slope_le b s radius hs hr w c).trans ?_
    have hrs : radius / s ≤ M := (div_le_iff₀ hs).mpr hR
    apply ENNReal.ofReal_le_ofReal
    change b ^ 2 * (radius / s) * ‖c‖ ≤ M * b ^ 2 * ‖c‖
    rw [mul_comm M]
    gcongr
  | quartic =>
    change wickSineLabelActivity b s (fun _ => 1 * wickChildLabelBudget
      (jetLocalQuartic D.p ((1 + KernelChart.z H) ^ 2 * c)) κ s) ≤ _
    simp only [one_mul]
    have h := wickJoinedNormAt_jetLocalQuartic_le D.p ((1 + KernelChart.z H) ^ 2 * c) κ b s hs
    rw [wickSineLabelActivity_child_eq_joinedNormAt_of_finite _ _ _ _ hb hs
      (h.trans_lt ENNReal.ofReal_lt_top)]
    exact h

/-- The selected child occupies its original position in the ordered tuple.
The ordinary siblings come from the literal prepared input. -/
@[expose] noncomputable def KernelChart.sineLocalMarkedBranch
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (m : SineLocalMark) (c : ℂ)
    (a : SingleMarkBranchIx (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) Unit) : JetKernel D.p :=
  let ζ := 1 + KernelChart.z H
  let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  let K := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p) (D.sineLocalMarkKernel H m c)
    (fun i => U.term (a.2.2.2.2 i))
  ((JetKernel.oneStepColorContraction (D.oldUnitPair H) (a.1 + 2) a.2.1 K).smul
    ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ

/-- Old-unit evaluation agrees with the canonical prepared contraction at the
same selected child and with its original sibling normalization. -/
theorem KernelChart.sineLocalMarkedBranch_eq_prepared
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (m : SineLocalMark) (c : ℂ)
    (a : SingleMarkBranchIx (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) Unit)
    (hζ : 1 + KernelChart.z H ≠ 0) :
    let ζ := 1 + KernelChart.z H
    let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
    let K := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p)
      ((D.sineLocalMarkKernel H m c).normalize ζ)
      (fun i => (U.term (a.2.2.2.2 i)).normalize ζ)
    D.sineLocalMarkedBranch H R m c a =
      (JetKernel.oneStepColorContraction (D.pair H) (a.1 + 2) a.2.1 K).smul
        ((a.1 + 2).factorial : ℂ)⁻¹ := by
  intro ζ U K
  let J := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p)
    (D.sineLocalMarkKernel H m c) (fun i => U.term (a.2.2.2.2 i))
  have hK : K = fun i => (J i).normalize ζ := by
    funext i
    refine Fin.succAboveCases a.2.2.1 ?_ (fun l => ?_) i <;>
      simp only [K, J, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hK, ← D.rescale_oldUnitPair H hζ,
    JetKernel.oneStepColorContraction_fieldUnits _ _ _ _ hζ]
  apply JetKernel.ext_value
  funext n l x
  simp only [KernelChart.sineLocalMarkedBranch, JetKernel.smul, JetKernel.normalize, J, U, ζ]
  ring

end TiltedIsing.Impl.RG.Packet3
