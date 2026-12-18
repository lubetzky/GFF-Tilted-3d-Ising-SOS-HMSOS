-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import Mathlib.Tactic

/-! # The sampled flow estimate at the common physical shell constants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Run the finite estimate at the constants shared by the planar
and torus shells. The input is the actual trimmed initial kernel, so
the estimate can use its compensated bound directly. The conclusion
uses the sampler for the physical chart (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_chartwiseF54Flow_of_initialAndShellBounds
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (J : ℕ)
    (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hεC : ε ≤ C.ε₀)
    (hshell : ∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j))
    (hζ : ∀ j ≤ J, ‖H.normalization j - 1‖ ≤ ε)
    (hlocal : ∀ j ≤ J, ((H.localCoefficients j).magnitude : ℝ) ≤ ε)
    (hinit : letI := lastMode_commonF54SamplingKernel
      (V.trim D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0) ≤
        ENNReal.ofReal (3 * C.cS * δ)) :
    @JetFlowTheorem1StatementWithSampling (jetF54SamplingKernel D) _
      C (fun j => sourceRGShellPairing D (g j)) D.shell H V J ε δ := by
  letI := lastMode_commonF54SamplingKernel
  let G := sourceRGIntegration D g
  let s := infraredScale D.shell
  let I := V.trim D.shell 0
  let A := 3 * C.cS * δ
  let S (j : ℕ) (hj : j ≤ J) := Classical.choice (hshell j hj).1.2
  have hd (j : ℕ) : JetSamplingKernel.Valid D.shell j :=
    (lastMode_commonF54SamplingKernel_eq_on_chart D j).2.2.mpr (jetF54SamplingKernel_valid D j)
  have hε := hδ.trans hδε
  have hA : 0 ≤ A := by dsimp [A]; positivity [C.cS_pos]
  have hAε : A ≤ 3 * C.cS * ε := mul_le_mul_of_nonneg_left hδε (by positivity [C.cS_pos])
  have hrad := jetFlowConstants_inputRadius_small C hcalc.cR_ge_one
  have hir (j : ℕ) (hj : j ≤ J + 1) :
      (G.irrelevantFlow D.shell H V j).normAt C.κ C.ρ (s j) ≤
        ENNReal.ofReal (jetFlowDecay ^ j * A + C.C₁ * (C.CLoc * ε) ^ 2) := by
    rw [← jetFlowFrom_eq_irrelevantFlowWithSampling]
    exact jetFlowFrom_norm_bound_of_shellControl C _ D.shell H I J ε A hε hεC hA hAε
      (V.trim_isIrrelevant D.shell 0) hinit S (fun l _ => hd (l + 1))
      (fun l _ => hcalc.trim_bound D.shell l (hd (l + 1)) _) hζ hlocal hrad.le j hj
  apply (lastMode_commonF54TheoremOne_iff_on_chart C _ D H V J ε δ).mp
  refine ⟨hir, ?_⟩
  intro j hj
  let U := G.flowInput D.shell H V j
  let N := (U.normAt C.κ C.ρ (s j)).toReal
  let K := G.betaKernel j (H.normalization j) U
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos, sub_pos.mpr hq]
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hforcing : 0 ≤ jetFlowDecay ^ j * A + C.C₁ * (C.CLoc * ε) ^ 2 :=
    add_nonneg (mul_nonneg (pow_nonneg hq _) hA) (mul_nonneg hC₁ (sq_nonneg _))
  have hU : U.normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal C.inputRadius := by
    apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans
    apply (add_le_add
      ((JetKernel.localize_normAt_le _ _ _ _ hs _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal j hj) hL)))
      (hir j (by omega))).trans
    change ENNReal.ofReal (C.CLoc * ε) +
      ENNReal.ofReal (jetFlowDecay ^ j * A + C.C₁ * (C.CLoc * ε) ^ 2) ≤ _
    rw [← ENNReal.ofReal_add (mul_nonneg hL hε) hforcing]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_assoc] using jetFlowConstants_input_norm_radius C ε A hε hεC hA hAε j
  have hUf : U.FiniteAt C.κ C.ρ (s j) := hU.trans_lt ENNReal.ofReal_lt_top
  have hN : ENNReal.ofReal N = U.normAt C.κ C.ρ (s j) := ENNReal.ofReal_toReal hUf.ne
  have hR : 0 ≤ C.inputRadius := by
    have hr := jetFlowConstants_input_norm_radius C ε A hε hεC hA hAε j
    linarith only [hr, mul_nonneg hL hε, hforcing]
  have hΛ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hsmall : (C.c₁ / C.cΓ) * N ≤ 1 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hR hU) hΛ).trans hrad.le
  have hζ' : ‖H.normalization j - 1‖ ≤ 1 / 96 :=
    (hζ j hj).trans (hεC.trans (C.epsilon_le.trans (min_le_left _ _)))
  have hreserve : (2 * ‖H.normalization j‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve _ hζ', C.gram_reserve]
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hb := G.betaKernel_pretrimNorm_bound_of_oneStepNormEstimate j C.κ C.ρ
    (s j) C.c₁ C.cΓ jetKernelOneStepSelfConstant (1 / 96) (H.normalization j)
    ((S j hj).oneStepEstimate C.ρ (1 / 96) (H.normalization j) hρ (by norm_num))
    hζ' hreserve hs.le hCs U N ENNReal.toReal_nonneg hN.ge hΛ hsmall
  have hKf : K.FiniteAt C.κ C.ρ (s j / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top C.κ_pos.le hs.le
      (hb.trans_lt ENNReal.ofReal_lt_top)
  change ENNReal.ofReal (((G.flowBeta D.shell H V j).magnitude : ℝ)) ≤ _
  rw [show G.flowBeta D.shell H V j = K.localReadout (s j / 2) by
    unfold JetKernelIntegration.flowBeta JetKernelIntegration.flowOutput
    rw [G.integration_sub_input, infraredScale_succ]]
  refine (hcalc.readout_bound _ K (s j / 2) (half_pos hs) hKf).trans ?_
  refine (mul_le_mul_right ((K.normAt_half_le_pretrimNorm C.κ C.ρ _ C.κ_pos.le hs.le).trans hb) _).trans ?_
  change _ ≤ ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) *
    (ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2) +
      ENNReal.ofReal (2 * (C.c₁ / C.cΓ)) * U.normAt C.κ C.ρ (s j)) *
      U.normAt C.κ C.ρ (s j)
  rw [← hN, ENNReal.ofReal_mul (by positivity : 0 ≤
    4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 + 2 * (C.c₁ / C.cΓ) * N),
    ENNReal.ofReal_add (by positivity : 0 ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2)
      (by positivity : 0 ≤ 2 * (C.c₁ / C.cΓ) * N),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (C.c₁ / C.cΓ))]
  simp only [mul_assoc, le_refl]

end TiltedIsing.Impl.Transfer
