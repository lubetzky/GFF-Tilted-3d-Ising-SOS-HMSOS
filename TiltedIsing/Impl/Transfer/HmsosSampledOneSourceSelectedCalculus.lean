-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # Calculus with a prescribed lower source degree weight -/

public section

namespace TiltedIsing.Impl.RG

/-- A common minimum degree weight can be imposed before choosing the
 calculus. Increasing the degree weight improves both Gram reserves.
The radius is then chosen at the resulting degree weight
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceCalculus_of_trimCost_and_degreeFloor
    [JetSamplingKernel] (cInit : ℝ) :
    ∃ κCap > (0 : ℝ), ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ κCap →
      ∀ (c₁ cΓ ρ₀ : ℝ), 0 < c₁ → 0 < cΓ →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧
        cInit ≤ C.cS ∧ ρ₀ ≤ C.ρ ∧ JetFlowCalculusBounds C := by
  obtain ⟨ST, cT, hST, hcT, trim⟩ := JetKernel.trim_normAt_le
  obtain ⟨SI, cI, hSI, hcI, initial⟩ := jetInitialEndpoint_trim_bound
  let cS := max cInit (max ST SI)
  have hcS : 1 ≤ cS := hST.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨min cT cI, lt_min hcT hcI, ?_⟩
  intro κ hκ c₁ cΓ ρ₀ hc₁ hcΓ
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ :=
    trim κ.val κ.property (hκ.trans (min_le_left _ _))
  let cR := 6 * cS * max M₁ M₂
  have hM : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  have hcR : 1 ≤ cR := by
    have h := mul_le_mul hcS hM (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp [cR]
    linarith
  have hcRold : 6 * ST * max M₁ M₂ ≤ cR :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_left ST SI).trans (le_max_right _ _)) (by norm_num))
      (zero_le_one.trans hM)
  obtain ⟨r, hr, hGram, hSelf⟩ := jetFlow_choose_degree cR cΓ
  let ρ := max r ρ₀
  have hρ : 1 ≤ ρ := hr.trans (le_max_left _ _)
  have hRatio : Real.sqrt cΓ / ρ ≤ Real.sqrt cΓ / r :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hr) (le_max_left _ _)
  have hGram' : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09 :=
    (mul_le_mul_of_nonneg_left hRatio (by norm_num)).trans hGram
  have hSelf' : 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have hC : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith
    have hSq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hρ)) hRatio 2
    exact (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 4 * cR * jetKernelOneStepSelfConstant)).trans hSelf
  obtain ⟨CL, hCL, readout⟩ := jetLocalReadout_norm_bound κ.val κ.property
  obtain ⟨C, hCK, hCS, hCR, hC1, hCG, hCρ, hCL', hCe⟩ :=
    jetFlow_choose_constants κ.val cS cR c₁ cΓ ρ CL (1 / 192) κ.property
      (zero_lt_one.trans_le hcS) (zero_lt_one.trans_le hcR) hc₁ hcΓ hρ hCL
      (by norm_num) hGram' hSelf'
  refine ⟨C, hCK, hC1, hCG, hCS.symm ▸ le_max_left _ _, hCρ.symm ▸ le_max_right _ _, ?_⟩
  constructor
  · simpa only [hCR] using hcR
  · exact hCe
  · intro D j hvalid p U
    have h := (htrim D j hvalid ρ p U).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hcRold) le_rfl bot_le bot_le)
    simpa only [hCK, hCρ, hCR] using h
  · intro p U s hs hU
    simpa only [hCK, hCρ, hCL'] using readout p U ρ s hρ hs (by simpa only [hCK, hCρ] using hU)
  · intro D hvalid ε hε U
    have h := initial κ (hκ.trans (min_le_right _ _)) D hvalid ε ρ
      (zero_le_one.trans hρ) (by simpa only [hCρ] using hε) U
    have hS : 3 * SI ≤ 3 * cS :=
      mul_le_mul_of_nonneg_left ((le_max_right ST SI).trans (le_max_right _ _)) (by norm_num)
    have h' := h.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hS) le_rfl bot_le bot_le)
    simpa only [hCK, hCρ, hCS] using h'

end TiltedIsing.Impl.RG
