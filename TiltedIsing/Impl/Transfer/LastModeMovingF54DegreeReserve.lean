-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonFlow
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # A common spatial exponent with a second degree weight for vacuum roots -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The smallest degree weight satisfying the Gram and self-contraction
reserves of `JetFlowConstants` at the given Gram and trimming constants. -/
@[expose] noncomputable def lastMode_minimumCalculusDegree (cR cΓ : ℝ) : ℝ :=
  let gap := (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2
  max 1 (max ((400 / 9 : ℝ) * Real.sqrt cΓ)
    (Real.sqrt (4 * cR * jetKernelOneStepSelfConstant * cΓ / gap)))

/-- Membership in the degree range of the numerical flow record. -/
theorem lastMode_calculusDegreeReserves_iff
    {cR cΓ ρ : ℝ} (hcΓ : 0 < cΓ) (hρ : 0 < ρ) :
    (1 ≤ ρ ∧ 4 * (Real.sqrt cΓ / ρ) ≤ 0.09 ∧
      4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2) ↔
    lastMode_minimumCalculusDegree cR cΓ ≤ ρ := by
  let gap := (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2
  have hg : 0 < gap := half_pos (sub_pos.mpr jetSharp_rate_gap)
  have hgram : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09 ↔
      (400 / 9 : ℝ) * Real.sqrt cΓ ≤ ρ := by
    rw [← mul_div_assoc, div_le_iff₀ hρ]
    constructor <;> intro h <;> linarith only [h]
  have hself : 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤ gap ↔
      Real.sqrt (4 * cR * jetKernelOneStepSelfConstant * cΓ / gap) ≤ ρ := by
    rw [div_pow, Real.sq_sqrt hcΓ.le, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hρ),
      Real.sqrt_le_left hρ.le, div_le_iff₀ hg, mul_comm gap]
  unfold lastMode_minimumCalculusDegree
  rw [max_le_iff, max_le_iff, hgram, hself]

private theorem lastMode_degreeReserves_mono
    {cR cΓ ρ ρ' : ℝ} (hcR : 0 ≤ cR) (hρ : 1 ≤ ρ) (hle : ρ ≤ ρ')
    (hGram : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09)
    (hSelf : 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2) :
    4 * (Real.sqrt cΓ / ρ') ≤ 0.09 ∧
      4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ') ^ 2 ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hRatio := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) hρpos hle
  have hConst : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hCoef : 0 ≤ 4 * cR * jetKernelOneStepSelfConstant :=
    mul_nonneg (mul_nonneg (by norm_num) hcR) hConst
  exact ⟨(mul_le_mul_of_nonneg_left hRatio (by norm_num)).trans hGram,
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg cΓ) (hρpos.trans_le hle).le) hRatio 2)
      hCoef).trans hSelf⟩

/-- The trimming cost is chosen before the shell line and Gram
constants. At those constants the flow calculus can use the minimum
degree weight, with a prescribed multiplier for the vacuum calculus
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54Calculi_with_minimumDegree (m : ℝ) :
    letI := lastMode_commonF54SamplingKernel
    ∃ k : ℝ, 0 < k ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ k →
      ∃ cR : ℝ, 1 ≤ cR ∧
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C Cvac : JetFlowConstants,
        C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ C.cR = cR ∧
        C.ρ = lastMode_minimumCalculusDegree cR cΓ ∧ JetFlowCalculusBounds C ∧
        Cvac.κ = κ.val ∧ Cvac.c₁ = c₁ ∧ Cvac.cΓ = cΓ ∧
        Cvac.ρ = max 1 m * C.ρ ∧ JetFlowCalculusBounds Cvac := by
  let := lastMode_commonF54SamplingKernel
  obtain ⟨ST, cT, hST, hcT, hTrim⟩ := JetKernel.trim_normAt_le
  obtain ⟨SI, cI, _, hcI, hInitial⟩ := jetInitialEndpoint_trim_bound
  let cS := max ST SI
  have hcS : 1 ≤ cS := hST.trans (le_max_left _ _)
  refine ⟨min cT cI, lt_min hcT hcI, ?_⟩
  intro κ hκ
  obtain ⟨M₁, M₂, hM₁, _, hTrim⟩ := hTrim κ.val κ.property (hκ.trans (min_le_left _ _))
  let cR := 6 * cS * max M₁ M₂
  have hM : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  have hcR : 1 ≤ cR := by
    have h := mul_le_mul hcS hM (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
    dsimp only [cR]
    nlinarith only [h]
  refine ⟨cR, hcR, ?_⟩
  intro c₁ cΓ hc₁ hcΓ
  have hTrimCost : 6 * ST * max M₁ M₂ ≤ cR :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (zero_le_one.trans hM)
  obtain ⟨CL, hCL, hReadout⟩ := jetLocalReadout_norm_bound κ.val κ.property
  have choose (ρ : ℝ) (hρ : 1 ≤ ρ) (hGram : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09)
      (hSelf : 4 * cR * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2) :
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ C.ρ = ρ ∧
        C.cR = cR ∧ JetFlowCalculusBounds C := by
    obtain ⟨C, hCκ, hCS, hCR, hC₁, hCΓ, hCρ, hCL', hCε⟩ :=
      jetFlow_choose_constants κ.val cS cR c₁ cΓ ρ CL (1 / 192) κ.property
        (zero_lt_one.trans_le hcS) (zero_lt_one.trans_le hcR) hc₁ hcΓ hρ hCL
        (by norm_num) hGram hSelf
    refine ⟨C, hCκ, hC₁, hCΓ, hCρ, hCR, ?_⟩
    constructor
    · simpa only [hCR] using hcR
    · exact hCε
    · intro D h hd p K
      have h := (hTrim D h hd ρ p K).trans
        (mul_le_mul (ENNReal.ofReal_le_ofReal hTrimCost) le_rfl bot_le bot_le)
      simpa only [hCκ, hCρ, hCR] using h
    · intro p K s hs hK
      simpa only [hCκ, hCρ, hCL'] using
        hReadout p K ρ s hρ hs (by simpa only [hCκ, hCρ] using hK)
    · intro D hd ε hρε W
      have h := hInitial κ (hκ.trans (min_le_right _ _)) D hd ε ρ
        (zero_le_one.trans hρ) (by simpa only [hCρ] using hρε) W
      have hCost : 3 * SI ≤ 3 * cS := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      simpa only [hCκ, hCρ, hCS] using
        h.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hCost) le_rfl bot_le bot_le)
  let ρ := lastMode_minimumCalculusDegree cR cΓ
  have hρ : 1 ≤ ρ := le_max_left _ _
  obtain ⟨_, hGram, hSelf⟩ := (lastMode_calculusDegreeReserves_iff hcΓ
    (zero_lt_one.trans_le hρ)).mpr (le_refl ρ)
  let ρvac := max 1 m * ρ
  have hle : ρ ≤ ρvac := le_mul_of_one_le_left (zero_le_one.trans hρ) (le_max_left _ _)
  obtain ⟨hGramVac, hSelfVac⟩ :=
    lastMode_degreeReserves_mono (zero_le_one.trans hcR) hρ hle hGram hSelf
  obtain ⟨C, hCκ, hC₁, hCΓ, hCρ, hCR, hCalc⟩ := choose ρ hρ hGram hSelf
  obtain ⟨Cvac, hVκ, hV₁, hVΓ, hVρ, _, hCalcVac⟩ := choose ρvac (hρ.trans hle) hGramVac hSelfVac
  exact ⟨C, Cvac, hCκ, hC₁, hCΓ, hCR, hCρ, hCalc, hVκ, hV₁, hVΓ,
    by rw [hVρ, hCρ], hCalcVac⟩

/-- The flow and enlarged vacuum calculi can use the same Gram constant
and exactly the prescribed degree multiplier. -/
theorem lastMode_f54Calculi_with_sharedGram (m : ℝ) :
    letI := lastMode_commonF54SamplingKernel
    ∃ k : ℝ, 0 < k ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ k →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C Cvac : JetFlowConstants,
        C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ JetFlowCalculusBounds C ∧
        Cvac.κ = κ.val ∧ Cvac.c₁ = c₁ ∧ Cvac.cΓ = cΓ ∧
        Cvac.ρ = max 1 m * C.ρ ∧ JetFlowCalculusBounds Cvac := by
  let := lastMode_commonF54SamplingKernel
  obtain ⟨k, hk, hchoose⟩ := lastMode_f54Calculi_with_minimumDegree m
  refine ⟨k, hk, fun κ hκ c₁ cΓ hc₁ hcΓ => ?_⟩
  obtain ⟨_, _, hchoose⟩ := hchoose κ hκ
  obtain ⟨C, Cvac, hκ', h₁, hΓ, _, _, hCalc, hvκ, hv₁, hvΓ, hvρ, hCalcVac⟩ :=
    hchoose c₁ cΓ hc₁ hcΓ
  exact ⟨C, Cvac, hκ', h₁, hΓ, hCalc, hvκ, hv₁, hvΓ, hvρ, hCalcVac⟩

/-- At one spatial exponent and line constant, a second choice 
calculus provides any prescribed multiple of the comparison degree weight.
The same Gram bound controls both calculations on the same planar flow.
The multiple (5/4) supplies the degree summation for the vacuum
comparison on the stopped torus (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54Calculi_with_degreeReserve (m : ℝ) (_hm : 0 ≤ m) :
    letI := lastMode_commonF54SamplingKernel
    ∃ k : ℝ, 0 < k ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ k →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
      ∃ C Cvac : JetFlowConstants,
        C.κ = κ.val ∧ C.c₁ = c₁ ∧ C.cΓ = cΓ ∧ JetFlowCalculusBounds C ∧
        Cvac.κ = κ.val ∧ Cvac.c₁ = c₁ ∧ cΓ ≤ Cvac.cΓ ∧
        m * C.ρ ≤ Cvac.ρ ∧ JetFlowCalculusBounds Cvac := by
  let := lastMode_commonF54SamplingKernel
  obtain ⟨k, hk, hchoose⟩ := lastMode_f54Calculi_with_sharedGram m
  refine ⟨k, hk, fun κ hκ c₁ cΓ hc₁ hcΓ => ?_⟩
  obtain ⟨C, Cvac, hCκ, hC₁, hCΓ, hcalc, hVκ, hV₁, hVΓ, hVρ, hcalcVac⟩ :=
    hchoose κ hκ c₁ cΓ hc₁ hcΓ
  refine ⟨C, Cvac, hCκ, hC₁, hCΓ, hcalc, hVκ, hV₁, hVΓ.ge, ?_, hcalcVac⟩
  rw [hVρ]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans C.rho_ge_one)

end TiltedIsing.Impl.Transfer
