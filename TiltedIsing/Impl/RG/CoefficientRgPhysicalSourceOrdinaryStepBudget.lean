-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
public import TiltedIsing.Impl.RG.CoefficientRgInitialRemainderBudget
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Finite-prefix norm control on the raw ordinary recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- One full raw step has a quantitative bound at the outgoing scale,
before subtracting the readout. The linear cost includes the ordinary
carry and the contracted single endpoint (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGGaussianStep_normalize_normAt_le_of_shellControl
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (shells j)) κ
      (infraredScale D.shell j) c₁ cΓ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    ((sourceRGGaussianStep D shells j K).normalize ζ).normAt κ ρ
      (infraredScale D.shell (j + 1)) ≤
      ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) * x) := by
  let s := infraredScale D.shell j
  let G := sourceRGIntegration D shells
  let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hCs) (sq_nonneg _)
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate ρ (1 / 96) ζ hρ le_rfl
  have hs := S.scale_pos
  have hcarry : (K.normalize ζ).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (4 * x) := by
    refine (K.rawCarry_normAt_halve_le S.kappa_nonneg hρ.le hs ζ hζ).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul le_rfl hK bot_le bot_le
  have hself : ((G.selfPart j K).normalize ζ).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (C * x) := by
    refine (((G.selfPart j K).normalize ζ).normAt_half_le_pretrimNorm κ ρ s
      S.kappa_nonneg hs.le).trans ((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate
      j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K).trans ?_)
    rw [ENNReal.ofReal_mul hC]
    exact mul_le_mul le_rfl hK bot_le bot_le
  have hb := G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K x hx hK
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hbranch : ((G.branchingPart j K).normalize ζ).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal (2 * x) := by
    refine (((G.branchingPart j K).normalize ζ).normAt_half_le_pretrimNorm κ ρ s
      S.kappa_nonneg hs.le).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hsmall)]
  rw [infraredScale_succ]
  change (((K.add (G.selfPart j K)).add (G.branchingPart j K)).normalize ζ).normAt
    κ ρ (s / 2) ≤ _
  rw [JetKernel.normalize_add, JetKernel.normalize_add]
  apply (JetKernel.add_normAt_le _ _ κ ρ (s / 2) (half_pos hs).le).trans
  apply (add_le_add ((JetKernel.add_normAt_le _ _ κ ρ (s / 2) (half_pos hs).le).trans
    (add_le_add hcarry hself)) hbranch).trans_eq
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * x) (mul_nonneg hC hx),
    ← ENNReal.ofReal_add (add_nonneg (by positivity) (mul_nonneg hC hx)) (by positivity)]
  congr 1
  dsimp only [C]
  ring

end TiltedIsing.Impl.RG
