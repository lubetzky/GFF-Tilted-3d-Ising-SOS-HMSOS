-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4JointArithmetic

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # Simultaneous degree margins for the restricted masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The degree selected before the activity threshold can satisfy the
ordinary and operator-envelope tests and both restricted trim tests.
The common moving Gram constant is twice the primitive constant.
The tagged ordinary induction uses the wide degree, while the
inherited marked induction uses the output degree. -/
theorem item4_choose_joint_degree_of_restrictedTrim
    (C Ctag Cmark cΓ : ℝ) (hC : 0 < C) (htag : 0 ≤ Ctag) (hmark : 0 ≤ Cmark) (hΓ : 0 < cΓ) :
    let q : ℝ := 24 / 25
    let G := ∑' n : ℕ, q ^ (n + 2)
    let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
    ∃ b : ℝ, 1 ≤ b ∧
      Real.sqrt (2 * cΓ) / (2 * b) ≤ 6 / 125 ∧
      Real.sqrt (2 * cΓ) / b ≤ 6 / 125 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * (2 * cΓ)) / b ≤ 4 / 5 ∧
      1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / b) ≤ 1 ∧
      C * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / (2 * b) / q) ^ 2) * G ≤
        (1 - c) / 4 ∧
      Ctag * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / (2 * b)) ^ 2) ≤
        (jetFlowDecay - c) / 2 ∧
      Cmark * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2) ≤
        (jetFlowDecay - c) / 2 := by
  intro q G c
  obtain ⟨b₀, hb₀, hw, hn, hu, hb, hlin⟩ := item4_choose_joint_degree C cΓ hC hΓ
  let T := max Ctag Cmark
  obtain ⟨b₁, hb₁, _, htrim⟩ := jetFlow_choose_degree T (2 * cΓ)
  let b := max b₀ b₁
  have hb₀b : b₀ ≤ b := le_max_left _ _
  have hb₁b : b₁ ≤ b := le_max_right _ _
  have hbp : 0 < b := zero_lt_one.trans_le (hb₀.trans hb₀b)
  have he : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hG : 0 ≤ G := tsum_nonneg (fun _ => by dsimp only [q]; positivity)
  have hq : 0 ≤ q := by norm_num [q]
  have hbig : Real.sqrt (2 * cΓ) / (2 * b) ≤ Real.sqrt (2 * cΓ) / b₁ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₁)
      (by linarith only [hb₁b, hbp])
  have hsmall : Real.sqrt (2 * cΓ) / b ≤ Real.sqrt (2 * cΓ) / b₁ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₁) hb₁b
  have hratio : Real.sqrt ((5 / 4) * (2 * cΓ)) / b ≤ Real.sqrt ((5 / 4) * (2 * cΓ)) / b₀ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₀) hb₀b
  refine ⟨b, hb₀.trans hb₀b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by gcongr)).trans hw
  · exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₀) hb₀b).trans hn
  · exact (add_le_add le_rfl hratio).trans hu
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (by norm_num : 0 ≤ (4 : ℝ)))).trans hb
  · have hfloor : Real.sqrt (2 * cΓ) / (2 * b) ≤ Real.sqrt (2 * cΓ) / (2 * b₀) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by gcongr)
    refine le_trans ?_ hlin
    gcongr
  · calc
      _ ≤ T * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b₁) ^ 2) := by
        gcongr
        exact le_max_left _ _
      _ = 4 * T * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b₁) ^ 2 := by ring
      _ ≤ _ := htrim
  · calc
      _ ≤ T * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b₁) ^ 2) := by
        gcongr
        exact le_max_right _ _
      _ = 4 * T * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b₁) ^ 2 := by ring
      _ ≤ _ := htrim

end TiltedIsing.Impl.RG.Packet3
