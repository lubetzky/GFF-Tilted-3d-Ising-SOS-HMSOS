-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

public section

open Classical ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Choose the calculus constants with a degree floor fixed by the consumer. -/
theorem jetFlow_choose_calculus_constants_with_degreeFloorAtSpatialWeight :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ ρmin c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ ρmin ≤ C.ρ ∧ JetFlowCalculusBounds C := by
  obtain ⟨ST, cT, hST, hcT, ht⟩ := JetKernel.trim_normAt_le
  obtain ⟨SI, cI, hSI, hcI, hi⟩ := jetInitialEndpoint_trim_bound
  let cS := max ST SI
  have hcS : 1 ≤ cS := hST.trans (le_max_left _ _)
  refine ⟨min cT cI, lt_min hcT hcI, ?_⟩
  intro κ hκ ρmin c₁ cΓ hc₁ hcΓ
  obtain ⟨M₁, M₂, hM₁, hM₂, ht⟩ := ht κ.val κ.property (hκ.trans (min_le_left _ _))
  let cR := 6 * cS * max M₁ M₂
  have hcR : 1 ≤ cR := by
    have hm : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
    have hh := mul_le_mul hcS hm (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp [cR]
    nlinarith only [hh]
  have hcRold : 6 * ST * max M₁ M₂ ≤ cR := by
    have hmax : 0 ≤ max M₁ M₂ := le_trans (by norm_num) (hM₁.trans (le_max_left _ _))
    dsimp [cR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ST SI) (by norm_num)) hmax
  obtain ⟨ρ₀, hρ₀, hgram₀, hself₀⟩ := jetFlow_choose_degree cR cΓ
  let ρ := max ρmin ρ₀
  have hρ : 1 ≤ ρ := hρ₀.trans (le_max_right ..)
  have hRatio : Real.sqrt cΓ / ρ ≤ Real.sqrt cΓ / ρ₀ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hρ₀) (le_max_right ..)
  have hRatio₀ : 0 ≤ Real.sqrt cΓ / ρ := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hgram := (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0 : ℝ) ≤ 4)).trans hgram₀
  have hself := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio₀ hRatio 2)
    (mul_nonneg (by positivity : 0 ≤ 4 * cR) jetKernelOneStepSelfConstant_nonneg)).trans hself₀
  obtain ⟨CL, hCL, hl⟩ := jetLocalReadout_norm_bound κ.val κ.property
  obtain ⟨C, hCK, hCS, hCR, hC1, hCG, hCP, hCL', hCe⟩ :=
    jetFlow_choose_constants κ.val cS cR c₁ cΓ ρ CL (1 / 192) κ.property
      (by linarith) (by linarith) hc₁ hcΓ hρ hCL (by norm_num) hgram hself
  refine ⟨C, hCK, hC1, hCG, hCP ▸ le_max_left _ _, ?_⟩
  constructor
  · simpa only [hCR] using hcR
  · exact hCe
  · intro D h hd p K
    have hb := (ht D h hd ρ p K).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hcRold) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCR] using hb
  · intro p K s hs hK
    simpa only [hCK, hCP, hCL'] using hl p K ρ s hρ hs (by simpa only [hCK, hCP] using hK)
  · intro D hd ε hρε W
    have hb := hi κ (hκ.trans (min_le_right _ _)) D hd ε ρ
      (by linarith) (by simpa only [hCP] using hρε) W
    have hcoef : 3 * SI ≤ 3 * cS := mul_le_mul_of_nonneg_left (le_max_right ST SI) (by norm_num)
    have hb' := hb.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hcoef) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCS] using hb'

/-- Fix a single degree floor across the admissible spatial weights. -/
theorem jetFlow_choose_calculus_constants_with_degreeFloor (ρmin : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ ρmin ≤ C.ρ ∧
        JetFlowCalculusBounds C := by
  obtain ⟨c, hc, hChoose⟩ := jetFlow_choose_calculus_constants_with_degreeFloorAtSpatialWeight
  exact ⟨c, hc, fun κ hκ => hChoose κ hκ ρmin⟩

end TiltedIsing.Impl.RG
