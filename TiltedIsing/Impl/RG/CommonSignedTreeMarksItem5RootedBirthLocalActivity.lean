-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalDifference
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaylorLocalBirthMass

/-! # Complete-label activity of the signed local birth -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5InputComponent

/-- Dimensionless variation at the current shell. -/
noncomputable def birthLocalSize {j : ℕ} (H K : Hist j) : ℝ :=
  ‖(K (Fin.last j)).1 - (H (Fin.last j)).1‖ +
    ‖KernelChart.z K - KernelChart.z H‖

private theorem birthLocal_ratio_sub_one_le {j : ℕ} (H K : Hist j)
    (hξ : (1 / 2 : ℝ) ≤ ‖1 + KernelChart.z K‖) :
    ‖(1 + KernelChart.z H) * (1 + KernelChart.z K)⁻¹ - 1‖ ≤
      2 * ‖KernelChart.z K - KernelChart.z H‖ := by
  let ξ := 1 + KernelChart.z K
  let ζ := 1 + KernelChart.z H
  have hn : 0 < ‖ξ‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hξ
  have hξ₀ : ξ ≠ 0 := norm_pos_iff.mp hn
  have h : ζ * ξ⁻¹ - 1 = (KernelChart.z H - KernelChart.z K) * ξ⁻¹ := by
    rw [← inv_mul_cancel₀ hξ₀]
    dsimp only [ξ, ζ]
    ring
  rw [h, norm_mul, norm_inv, norm_sub_rev (KernelChart.z H)]
  have hi : ‖ξ‖⁻¹ ≤ 2 := (inv_le_comm₀ hn (by norm_num)).mpr (by simpa using hξ)
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem birthLocalCoordinates_norm_le {j : ℕ} (H K : Hist j)
    (hξ : (1 / 2 : ℝ) ≤ ‖1 + KernelChart.z K‖) (hK : ‖(K (Fin.last j)).1‖ ≤ 1) :
    ‖birthLocalCoordinates H K‖ ≤ 2 * birthLocalSize H K := by
  let c := (H (Fin.last j)).1
  let c' := (K (Fin.last j)).1
  let α := (1 + KernelChart.z H) * (1 + KernelChart.z K)⁻¹
  let d := c' - c
  let e := (α - 1) • c'
  have hv : birthLocalCoordinates H K = (d.1 + e.1, (d.2.1 + e.2.1, d.2.2)) := by
    apply Prod.ext
    · funext w
      change α * c'.1 w - c.1 w = c'.1 w - c.1 w + (α - 1) * c'.1 w
      ring
    · apply Prod.ext
      · funext w ax
        change α * c'.2.1 w ax - c.2.1 w ax = c'.2.1 w ax - c.2.1 w ax + (α - 1) * c'.2.1 w ax
        ring
      · rfl
  have he : ‖e‖ ≤ 2 * ‖KernelChart.z K - KernelChart.z H‖ := by
    rw [show e = (α - 1) • c' from rfl, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hK).trans (birthLocal_ratio_sub_one_le H K hξ)
  have hd : ‖d‖ + ‖e‖ ≤ 2 * birthLocalSize H K := by
    unfold birthLocalSize
    change ‖d‖ + ‖e‖ ≤ 2 * (‖d‖ + _)
    linarith only [he, norm_nonneg d]
  rw [hv, Prod.norm_def, Prod.norm_def (d.2.1 + e.2.1, d.2.2)]
  apply max_le
  · exact ((norm_add_le _ _).trans (add_le_add (norm_fst_le d) (norm_fst_le e))).trans hd
  · apply max_le
    · exact ((norm_add_le _ _).trans
        (add_le_add ((norm_fst_le d.2).trans (norm_snd_le d)) ((norm_fst_le e.2).trans (norm_snd_le e)))).trans hd
    · exact ((norm_snd_le d.2).trans (norm_snd_le d)).trans ((le_add_of_nonneg_right (norm_nonneg e)).trans hd)

private theorem birthLocalKernel_joined_le (D : KernelChart) {j : ℕ} (H K : Hist (j + 1))
    (κ b : ℝ) (hζ : ‖1 + KernelChart.z H‖ ≤ 2) (kind : Item5InputComponent) :
    let s := infraredScale D.shell (j + 1)
    wickJoinedNormAt (birthLocalKernel D H K kind) κ b s ≤
      ENNReal.ofReal ((6 * b ^ 2 + 5 * b ^ 4) * ‖birthLocalCoordinates H K‖) := by
  intro s
  let v := birthLocalCoordinates H K
  let ζ := 1 + KernelChart.z H
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hz : wickJoinedNormAt (JetKernel.zero D.p) κ b s = 0 := by
    simp [wickJoinedNormAt, JetKernel.zero]
  cases kind with
  | regular =>
    cases hD : D.loc with
    | sine => simp [birthLocalKernel, hD, hz]
    | taylor =>
      obtain ⟨_, h⟩ := D.item4_taylorLocalDirections_joined hD j κ b ζ 0 (v, 0) 0
        le_rfl hζ (by simp)
      simp only [zero_mul, mul_zero, add_zero, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true,
        ite_false, ite_true] at h
      simp only [birthLocalKernel, hD, ite_true]
      exact (wickJoinedNormAt_add_le _ _ κ b s).trans (by simpa only [add_comm] using h)
  | mass w =>
    refine (wickJoinedNormAt_jetLocalMass_le D.p w (v.1 w) κ b s hs).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left ((norm_le_pi_norm v.1 w).trans (norm_fst_le v))
      (sq_nonneg b)
    nlinarith only [h, show 0 ≤ b ^ 2 * ‖v‖ by positivity, show 0 ≤ b ^ 4 * ‖v‖ by positivity]
  | quartic =>
    refine (wickJoinedNormAt_jetLocalQuartic_le D.p (ζ ^ 2 * v.2.2) κ b s hs).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h₀ : ‖ζ ^ 2 * v.2.2‖ ≤ 4 * ‖v‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (by nlinarith only [hζ, norm_nonneg ζ])
        ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _) (by norm_num)
    have h := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ b ^ 4 by positivity)
    nlinarith only [h, show 0 ≤ b ^ 2 * ‖v‖ by positivity, show 0 ≤ b ^ 4 * ‖v‖ by positivity]
  | oldSlope w ax => exact hz.le.trans bot_le
  | kinetic w ax => exact hz.le.trans bot_le

/-- Label slice for the complete signed local change. Its slope radius
is charged only to the slope occurrence. The fresh local part has no
untouched interaction tag. -/
noncomputable def birthLocalLabelSlice (D : KernelChart) {j n : ℕ} (H K : Hist j)
    (κ R : ℝ) (keep : List (Option ℕ) → Prop) (kind : Item5InputComponent)
    (l : Fin n → JetLeg) : ℝ :=
  if keep [] then
    match birthLocalSlope D H K kind with
    | none => wickChildLabelBudget (birthLocalKernel D H K kind) κ (infraredScale D.shell j) l
    | some (wa, c) => R * wickSineSlopeLabelSlice wa.1 c l
  else 0

/-- Bound every local component's total label activity by the physical
history change. In particular a tag test that rejects the empty list
makes this entire contribution zero. -/
theorem birthLocalLabelSlice_activity_le (D : KernelChart) {j : ℕ} (H K : Hist (j + 1))
    (κ b R M : ℝ) (hb : 0 < b) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hζ : ‖1 + KernelChart.z H‖ ≤ 2) (hξ : (1 / 2 : ℝ) ≤ ‖1 + KernelChart.z K‖)
    (hK : ‖(K (Fin.last (j + 1))).1‖ ≤ 1) (keep : List (Option ℕ) → Prop)
    (kind : Item5InputComponent) :
    let s := infraredScale D.shell (j + 1)
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    R ≤ M * s →
    wickSineLabelActivity b s (fun _ l => birthLocalLabelSlice D H K κ R keep kind l) ≤
      if keep [] then ENNReal.ofReal (C * birthLocalSize H K) else 0 := by
  intro s C hrad
  by_cases hk : keep []
  · simp only [birthLocalLabelSlice, hk, ite_true]
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let A := birthLocalSize H K
    let u := ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
    have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 ≤ A := by unfold A birthLocalSize; positivity
    have hv := birthLocalCoordinates_norm_le H K hξ hK
    have hβ := birthLocal_ratio_sub_one_le H K hξ
    have hβA : ‖(1 + KernelChart.z H) * (1 + KernelChart.z K)⁻¹ - 1‖ ≤ 2 * A :=
      hβ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num))
    cases hkind : birthLocalSlope D H K kind with
    | none =>
      have hJ := birthLocalKernel_joined_le D H K κ b hζ kind
      rw [wickSineLabelActivity_child_eq_joinedNormAt_of_finite _ κ b s hb hs
        (hJ.trans_lt ENNReal.ofReal_lt_top)]
      refine hJ.trans (ENNReal.ofReal_le_ofReal ?_)
      refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
      dsimp only [C]
      have hx : 0 ≤ 2 * M * b ^ 2 * (1 + u) * A := by positivity
      change (6 * b ^ 2 + 5 * b ^ 4) * (2 * A) ≤ _
      nlinarith only [hx]
    | some p =>
      have hcoef : ‖p.2‖ ≤ 2 * A * (1 + u) := by
        have hjet (w ax : Fin 2) : ‖D.unitJet w ax‖ ≤ u :=
          Finset.single_le_sum (f := fun wa : Fin 2 × Fin 2 => ‖D.unitJet wa.1 wa.2‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ (w, ax))
        cases kind with
        | regular | mass | quartic => cases hkind
        | oldSlope w ax =>
          cases hkind
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          have hp := mul_le_mul hβA (hjet w ax) (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
          let v := birthLocalCoordinates H K
          have hval : ‖v.2.1 w ax‖ ≤ 2 * A :=
            (norm_le_pi_norm _ ax).trans ((norm_le_pi_norm _ w).trans
              ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
          linarith only [hp, hval]
        | kinetic w ax =>
          cases hkind
          rw [norm_mul]
          have hp := mul_le_mul hβA (hjet w ax) (norm_nonneg _) (by positivity : 0 ≤ 2 * A)
          linarith only [hp, hA]
      refine (wickSineLabelActivity_slope_le b s R hs hR _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      have hr' := (div_le_iff₀ hs).mpr hrad
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hr' (sq_nonneg b)) hcoef
        (norm_nonneg _) (by positivity)).trans ?_
      dsimp only [C]
      have hx : 0 ≤ (2 * (6 * b ^ 2 + 5 * b ^ 4)) * A := by positivity
      change b ^ 2 * M * (2 * A * (1 + u)) ≤ _
      nlinarith only [hx]
  · simp [birthLocalLabelSlice, hk, wickSineLabelActivity]

end TiltedIsing.Impl.RG.Packet3.Item5InputComponent
