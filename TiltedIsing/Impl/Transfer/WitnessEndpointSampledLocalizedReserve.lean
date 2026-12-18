-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # A common degree reserve for the localized marked recursion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

private theorem sampledLocalizedDegreeChoice (cR cΓ K : ℝ) (hcR : 0 ≤ cR)
    (hcΓ : 0 < cΓ) (hK : 0 < K) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧
      4 * (Real.sqrt cΓ / ρ) ≤ 0.09 ∧
      4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 ∧
      K * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) ≤ 1 / 16 := by
  obtain ⟨ρ₀, hρ₀, hgram, hself⟩ := jetFlow_choose_degree cR cΓ
  let b := 4 * K * jetKernelOneStepSelfConstant * cΓ
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let ρ := max ρ₀ (Real.sqrt (16 * b))
  have hρ : 1 ≤ ρ := hρ₀.trans (le_max_left _ _)
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hmon := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ)
    (zero_lt_one.trans_le hρ₀) (le_max_left ρ₀ (Real.sqrt (16 * b)))
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hmon (by norm_num)).trans hgram
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hρpos.le) hmon 2)
      (by positivity)).trans hself
  · have hsq : 16 * b ≤ ρ ^ 2 := by
      rw [← Real.sq_sqrt (mul_nonneg (by norm_num) hb)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_pow, Real.sq_sqrt hcΓ.le, ← mul_div_assoc, ← mul_div_assoc]
    refine (div_le_iff₀ (sq_pos_of_pos hρpos)).mpr ?_
    calc
      _ = b := by dsimp only [b]; ring
      _ ≤ (1 / 16) * ρ ^ 2 := by linarith

/-- The common calculus constants can be selected with any
prescribed positive trimming multiplier in the marked self-contraction
reserve. The degree weight is chosen after the spatial exponent and
the shell constants and before the members, tori and insertions.
The ordinary calculus retains its original trimming and readout bounds. -/
theorem witnessEndpoint_sampledCalculusConstants_with_localizedReserve
    [JetSamplingKernel] (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧
        JetFlowCalculusBounds C ∧
        (1 + 64 * B * (128 / (C.κ / 2) ^ 2)) *
          (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) ≤ 1 / 16 := by
  obtain ⟨ST, cT, hST, hcT, ht⟩ := JetKernel.trim_normAt_le
  obtain ⟨SI, cI, hSI, hcI, hi⟩ := jetInitialEndpoint_trim_bound
  let cS := max ST SI
  have hcS : 1 ≤ cS := hST.trans (le_max_left _ _)
  refine ⟨min cT cI, lt_min hcT hcI, ?_⟩
  intro κ hκ c₁ cΓ hc₁ hcΓ
  obtain ⟨M₁, M₂, hM₁, _, ht⟩ := ht κ.val κ.property (hκ.trans (min_le_left _ _))
  let cR := 6 * cS * max M₁ M₂
  have hM : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  have hcR : 1 ≤ cR := by
    have hh := mul_le_mul hcS hM (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp only [cR]
    nlinarith only [hh]
  have hcRold : 6 * ST * max M₁ M₂ ≤ cR := by
    dsimp only [cR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ST SI) (by norm_num))
      ((by norm_num : (0 : ℝ) ≤ 1).trans hM)
  let K := 1 + 64 * B * (128 / (κ.val / 2) ^ 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨ρ, hρ, hgram, hself, hreserve⟩ :=
    sampledLocalizedDegreeChoice cR cΓ K (zero_le_one.trans hcR) hcΓ hK
  obtain ⟨CL, hCL, hl⟩ := jetLocalReadout_norm_bound κ.val κ.property
  obtain ⟨C, hCK, hCS, hCR, hC₁, hCG, hCP, hCL', hCe⟩ :=
    jetFlow_choose_constants κ.val cS cR c₁ cΓ ρ CL (1 / 192) κ.property
      (by linarith) (by linarith) hc₁ hcΓ hρ hCL (by norm_num) hgram hself
  refine ⟨C, hCK, hC₁, hCG, ?_, by simpa only [hCK, hCG, hCP, K] using hreserve⟩
  constructor
  · simpa only [hCR] using hcR
  · exact hCe
  · intro D h hd p V
    have hb := (ht D h hd ρ p V).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hcRold) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCR] using hb
  · intro p V s hs hV
    simpa only [hCK, hCP, hCL'] using hl p V ρ s hρ hs (by simpa only [hCK, hCP] using hV)
  · intro D hd ε hρε W
    have hb := hi κ (hκ.trans (min_le_right _ _)) D hd ε ρ
      (by linarith) (by simpa only [hCP] using hρε) W
    have hcoef : 3 * SI ≤ 3 * cS := mul_le_mul_of_nonneg_left (le_max_right ST SI) (by norm_num)
    have hb' := hb.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hcoef) le_rfl bot_le bot_le)
    simpa only [hCK, hCP, hCS] using hb'

/-- With the marked degree reserve, a smaller positive ordinary activity
radius makes the one-step irrelevant source-jet bound contract at the
rational rate `7/12`, which is strictly below `2^(-3/4)`. -/
theorem witnessEndpoint_sampledLocalizedContraction_of_reserve
    (K b : ℝ) (hK : 0 < K) (hself : K * b ≤ 1 / 16) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ r → (25 / 48 : ℝ) + K * (b + 2 * x / (1 - x)) / 2 ≤ 7 / 12 := by
  let r := min (1 / 32 : ℝ) (1 / (64 * K))
  refine ⟨r, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro x hx hx'
  have hx₃₂ : x ≤ 1 / 32 := hx'.trans (min_le_left _ _)
  have hxK : x ≤ 1 / (64 * K) := hx'.trans (min_le_right _ _)
  have hbranch : 2 * x / (1 - x) ≤ 4 * x := by
    apply (div_le_iff₀ (by linarith)).mpr
    have hh := mul_nonneg hx (show 0 ≤ 1 / 2 - x by linarith)
    nlinarith only [hh]
  have hkx := (le_div_iff₀ (by positivity : 0 < 64 * K)).mp hxK
  have hbranchK := mul_le_mul_of_nonneg_left hbranch hK.le
  nlinarith only [hkx, hbranchK, hself]

end TiltedIsing.Impl.Transfer
