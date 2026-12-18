-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RatioBirth

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RatioBirth
import Mathlib.Tactic

/-! # The incoming-ratio birth pays the degree factor once -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Multiplication by the differentiated field divisor uses the wide
degree reserve just at the birth. The local readout charges its actual
quadratic and quartic degrees, including on the sine chart. The same
bound applies after restricting the input family to the initial tag. -/
theorem KernelChart.item4_ratioBirth_activity_of_wide (D : KernelChart)
    (b B : ℝ) (hb : 0 < b) (hbB : b < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} (j : ℕ) (κ : ℝ) (K : I → JetKernel D.p)
      (z ζ : ℂ), 1 / 2 ≤ ‖ζ‖ →
      let t := infraredScale D.shell (j + 1)
      let f (m : ℕ) := -(m : ℂ) * z / ζ
      (∑' i, D.item4OutputActivity j κ b ((K i).degreeMultiply f)) ≤
        ENNReal.ofReal (C * ‖z‖) * (∑' i, D.item4OutputActivity j κ B (K i)) := by
  obtain ⟨A, hA, hDegree⟩ := item4_degreeMultiply_normAt_le_of_reserve (p := D.p) b B hb hbB
  let C := max (2 * A) 4
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro I j κ K z ζ hζ t f
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have hζ' : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hζ
  have hf (m : ℕ) : ‖f m‖ ≤ 2 * ‖z‖ * (m : ℝ) := by
    simp only [f, norm_div, norm_mul, norm_neg, Complex.norm_natCast]
    apply (div_le_iff₀ hζ').2
    have h := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2 * ‖z‖ * (m : ℝ) by positivity)
    nlinarith only [h]
  have hF (m : ℕ) : ‖f m‖ ≤ (2 * ‖z‖) * ((m : ℝ) + 1) :=
    (hf m).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have hTrim : wickJoinedNormAt (D.rem (j + 1) ((K i).degreeMultiply f)) κ b t ≤
      ENNReal.ofReal (C * ‖z‖) * wickJoinedNormAt (D.rem (j + 1) (K i)) κ B t := by
    rw [D.item4_rem_degreeMultiply, ← wickJoinedReweight_normAt _ _ _ _ ht,
      item4_wickJoinedReweight_degreeMultiply]
    refine (hDegree _ f (2 * ‖z‖) κ t (by positivity) ht hF).trans ?_
    rw [wickJoinedReweight_normAt _ _ _ _ ht]
    apply mul_le_mul_left
    exact ENNReal.ofReal_le_ofReal (by
      rw [show A * (2 * ‖z‖) = (2 * A) * ‖z‖ by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hRead : ‖jetFlowLocalEncode (((K i).degreeMultiply f).localReadout t)‖ ≤
      C * ‖z‖ * ‖jetFlowLocalEncode ((K i).localReadout t)‖ := by
    let it := (K i).localReadout t
    rw [item4_readout_degreeMultiply]
    change max ‖f 1 • it.nu‖ (max ‖f 1 • it.slope‖ ‖f 2 * it.quartic‖) ≤
      C * ‖z‖ * max ‖it.nu‖ (max ‖it.slope‖ ‖it.quartic‖)
    simp only [norm_smul, norm_mul]
    have h1 : ‖f 1‖ ≤ C * ‖z‖ := (hf 1).trans (by
      norm_num
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_right _ _))
    have h2 : ‖f 2‖ ≤ C * ‖z‖ := (hf 2).trans (by
      norm_num
      rw [mul_comm (2 * ‖z‖), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) * 2 ≤ C by
        calc _ = 4 := by norm_num
             _ ≤ C := le_max_right _ _) (norm_nonneg _))
    have h0 : 0 ≤ C * ‖z‖ := by positivity
    exact max_le
      (mul_le_mul h1 (le_max_left _ _) (norm_nonneg _) h0)
      (max_le (mul_le_mul h1 ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _) h0)
        (mul_le_mul h2 ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _) h0))
  change wickJoinedNormAt (D.rem (j + 1) ((K i).degreeMultiply f)) κ b t +
    ENNReal.ofReal ‖jetFlowLocalEncode (((K i).degreeMultiply f).localReadout t)‖ ≤ _
  rw [KernelChart.item4OutputActivity, mul_add]
  exact add_le_add hTrim ((ENNReal.ofReal_le_ofReal hRead).trans_eq (ENNReal.ofReal_mul (by positivity)))

end TiltedIsing.Impl.RG.Packet3
