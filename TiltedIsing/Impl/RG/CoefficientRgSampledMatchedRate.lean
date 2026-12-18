-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import Mathlib.Tactic

/-! # Relaxing the activity exponent of a sampled matched member -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers

variable {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}

/-- A smaller positive exponent enlarges the activity bound at nonnegative
temperature without changing the sampled action, causal history or endpoint.
This permits the moving flow and UV comparison to use one exponent. -/
@[expose] noncomputable def CoefficientRgSampledMatchedBulkFlowOutput.withMovingExponent
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ O.movingExponent) (hβ : 0 ≤ O.beta) :
    CoefficientRgSampledMatchedBulkFlowOutput D κ ρ := by
  let d := O.movingConstant * Real.exp (-cd * Real.rpow O.beta (2 / 5 : ℝ))
  have hd : 0 < d := mul_pos O.movingConstant_pos (Real.exp_pos _)
  have h : O.dBeta ≤ d := by
    rw [O.dBeta_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Real.rpow_nonneg hβ _)))
      O.movingConstant_pos.le
  have hsq := pow_le_pow_left₀ O.dBeta_pos.le h 2
  exact { O with
    movingExponent := cd
    movingExponent_pos := hcd
    dBeta := d
    dBeta_pos := hd
    dBeta_eq := rfl
    matchingBound := O.matchingBound.trans (mul_le_mul_of_nonneg_left h O.matchingConstant_pos.le)
    flowBound := by
      obtain ⟨C, hC, hflow⟩ := O.flowBound
      exact ⟨C, hC, fun j => (hflow j).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC.le) (by positivity))⟩
    limitingQuarticBound := by
      obtain ⟨C, hC, hlimit⟩ := O.limitingQuarticBound
      exact ⟨C, hC, hlimit.trans (mul_le_mul_of_nonneg_left h hC.le)⟩
    referenceNormalizationBound := by
      obtain ⟨C, hC, hratio⟩ := O.referenceNormalizationBound
      exact ⟨C, hC, fun j => (hratio j).trans (mul_le_mul_of_nonneg_left hsq hC.le)⟩ }

/-- Relax the exponent at the same sampled flow, with its original first-step
tie and endpoint budget. This changes only the activity estimate. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.isMatchedFlowMember_withMovingExponent
    [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters)
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (hO : O.IsMatchedFlowMember MP F β hβ ξ hξ w)
    (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ MP.cd) :
    let O' := O.withMovingExponent cd hcd (hle.trans_eq hO.2.2.2.1.symm)
      (hO.1.symm ▸ (F.beta_positive β hβ).le)
    O'.IsMatchedFlowMember { MP with cd := cd, cd_pos := hcd } F β hβ ξ hξ w := by
  intro O'
  have h : O.dBeta ≤ O'.dBeta := by
    change O.dBeta ≤ O.movingConstant * Real.exp (-cd * Real.rpow O.beta (2 / 5 : ℝ))
    rw [O.dBeta_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hle.trans_eq hO.2.2.2.1.symm))
        (Real.rpow_nonneg (hO.1.symm ▸ (F.beta_positive β hβ).le) _))) O.movingConstant_pos.le
  obtain ⟨hβO, hw, hCd, _, hε, hδ, hBudget, hBounds, hGrad, hCausal, hDisp, hInit, hShell, hTie⟩ := hO
  obtain ⟨hClose, hFlow, hLimit, hRatio⟩ := hBounds
  refine ⟨hβO, hw, hCd, rfl, hε, hδ.trans h, hBudget, ?_, hGrad, hCausal, hDisp, hInit, hShell, hTie⟩
  refine ⟨hClose.trans (mul_le_mul_of_nonneg_left h MP.C_pos.le), ?_,
    hLimit.trans (mul_le_mul_of_nonneg_left h MP.C_pos.le), ?_⟩
  · exact fun j => (hFlow j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h MP.C_pos.le) (by positivity))
  · exact fun j => (hRatio j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ O.dBeta_pos.le h 2) MP.C_pos.le)

end TiltedIsing.Impl.RG
