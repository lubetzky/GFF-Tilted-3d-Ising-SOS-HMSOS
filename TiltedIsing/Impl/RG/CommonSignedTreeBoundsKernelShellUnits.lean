-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation

import Mathlib.Tactic

/-! # Primitive shell estimates after changing field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace

/-- A bounded scalar change of the pairing scales the line and squared
Gram constants by the same factor. -/
noncomputable def rescalePairing_shellControl {p} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (c : ℂ) (M : ℝ) (hM : 0 < M) (hc : ‖c‖ ≤ M) :
    JetKernelTreeShellControl (rescalePairing g c) κ s (M * c₁) (M * cΓ) := by
  letI gramNorm := S.normedGroup
  letI gramInner := S.innerSpace
  let u := Real.sqrt M
  have hu : 0 < u := Real.sqrt_pos.mpr hM
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hsqrt : Real.sqrt (M * cΓ * s) = u * Real.sqrt (cΓ * s) := by
    rw [mul_assoc, Real.sqrt_mul hM.le]
  refine {
    gramSpace := S.gramSpace
    left := fun l => (u : ℂ) • S.left l
    right := fun l => ((u : ℂ)⁻¹ * c) • S.right l
    kappa_nonneg := S.kappa_nonneg
    scale_pos := S.scale_pos
    line_pos := mul_pos hM S.line_pos
    gram_pos := mul_pos hM S.gram_pos
    gram := ?_
    left_bound := ?_
    right_bound := ?_
    line_summable := ?_
    line_bound := ?_ }
  · intro l m
    change c * g.value l m = ⟪(u : ℂ) • S.left l, ((u : ℂ)⁻¹ * c) • S.right m⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← S.gram]
    simp only [← mul_assoc, mul_inv_cancel₀ huC, one_mul]
  · intro l
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, hsqrt, mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.left_bound l) hu.le
  · intro l
    have hs : ‖(u : ℂ)⁻¹ * c‖ ≤ u := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
      calc
        _ ≤ u⁻¹ * M := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hu.le)
        _ = u := by
          rw [show M = u ^ 2 from (Real.sq_sqrt hM.le).symm]
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
    rw [norm_smul, hsqrt, mul_assoc]
    exact mul_le_mul hs (S.right_bound l) (norm_nonneg _) hu.le
  · intro l m
    simp only [rescalePairing, norm_mul, mul_assoc]
    exact (S.line_summable l m).mul_left ‖c‖
  · intro l m
    simp only [rescalePairing, norm_mul, mul_assoc, tsum_mul_left]
    calc
      _ ≤ ‖c‖ * (c₁ * s ^ (l.2.order + m.2.order) / s) :=
        mul_le_mul_of_nonneg_left (S.line_bound l m) (norm_nonneg c)
      _ ≤ M * (c₁ * s ^ (l.2.order + m.2.order) / s) :=
        mul_le_mul_of_nonneg_right hc (by positivity [S.line_pos, S.scale_pos])
      _ = _ := by ring

/-- Near-unit incoming field ratios give uniform primitive control in
the old units. The line-to-Gram ratio is preserved. -/
noncomputable def KernelChart.oldUnitPair_shellControl (D : KernelChart) {j : ℕ}
    (h : Hist j) {κ s c₁ cΓ : ℝ} (P : JetKernelTreeShellControl (D.pair h) κ s c₁ cΓ)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 96) :
    JetKernelTreeShellControl (D.oldUnitPair h) κ s (2 * c₁) (2 * cΓ) := by
  let ζ := 1 + KernelChart.z h
  have hr := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hr
  have hd : ‖ζ - 1‖ ≤ 1 / 96 := by
    change ‖1 + KernelChart.z h - 1‖ ≤ _
    simpa [add_comm (1 : ℂ)] using hz
  have hn : 0 < ‖ζ‖ := by linarith
  have hi : ‖ζ⁻¹‖ ≤ 2 := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ hn).mpr (by linarith)
  exact rescalePairing_shellControl P ζ⁻¹ 2 (by norm_num) hi

end TiltedIsing.Impl.RG.Packet3
