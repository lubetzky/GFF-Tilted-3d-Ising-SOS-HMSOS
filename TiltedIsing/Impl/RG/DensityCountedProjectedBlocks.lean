-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalBlocks
public import TiltedIsing.Impl.RG.CoefficientRgSourceFlowMemory

/-! # Projected blocks of the counted physical source flow -/

public section

namespace TiltedIsing.Impl.RG

local notation "E" => Fin 2 → Fin 2 → ℂ
local notation "X" => SourceRGRawSourceSpace

variable {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ C : ℝ}
  {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}

/-- At the centered source anchor, project the counted shell remainders
and retain the causal carry on the incoming remainder. -/
@[expose] noncomputable def HmsosSampledOneSourceShellOperators.projectedFlow
    (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (P : X →L[ℂ] X) (carry : ℕ → X →L[ℂ] X) : SourceFlowBlocks E X where
  ζ j := (O.prescribedHistory.normalization j)⁻¹
  α j := (op j).branchLocal.comp (ContinuousLinearMap.inl ℂ E X)
  b j := (op j).selfLocal + (op j).branchLocal.comp (ContinuousLinearMap.inr ℂ E X)
  c j := P.comp ((op j).branchRemainder.comp (ContinuousLinearMap.inl ℂ E X))
  t j := carry j + P.comp
    ((op j).selfRemainder + (op j).branchRemainder.comp (ContinuousLinearMap.inr ℂ E X))

/-- Only the branch blocks need the ordinary interaction factor. The local
readout of an incoming remainder also includes the single-child contraction. -/
theorem HmsosSampledOneSourceShellOperators.projectedFlow_bounds
    (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    {P : X →L[ℂ] X} {carry : ℕ → X →L[ℂ] X}
    (hP : ‖P‖ ≤ 1) (hCarry : ∀ j, ‖carry j‖ ≤ 289 / 512)
    (hd : O.dBeta ≤ 1) (hCold : C * O.dBeta ≤ 1 / 128) (j : ℕ) :
    let S := HmsosSampledOneSourceShellOperators.projectedFlow op P carry
    ‖S.α j‖ ≤ C * O.dBeta ∧ ‖S.b j‖ ≤ 2 * C ∧
      ‖S.c j‖ ≤ C * O.dBeta ∧ ‖S.t j‖ ≤ 19 / 32 := by
  intro S
  have hC : 0 ≤ C := (norm_nonneg _).trans (op j).self_norm.1
  have hα : ‖S.α j‖ ≤ C * O.dBeta := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_inl_le_one).trans (op j).branch_norm.1
  have hLocal : ‖(op j).branchLocal.comp (ContinuousLinearMap.inr ℂ E X)‖ ≤ C * O.dBeta :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_inr_le_one).trans (op j).branch_norm.1)
  have hRem : ‖(op j).branchRemainder.comp (ContinuousLinearMap.inr ℂ E X)‖ ≤ C * O.dBeta :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_inr_le_one).trans (op j).branch_norm.2)
  have hL : C * O.dBeta ≤ C := mul_le_of_le_one_right hC hd
  refine ⟨hα, ?_, ?_, ?_⟩
  · exact (norm_add_le _ _).trans (by linarith only [(op j).self_norm.1, hLocal, hL])
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_inl_le_one).trans (op j).branch_norm.2)
  · have hSum : ‖(op j).selfRemainder +
        (op j).branchRemainder.comp (ContinuousLinearMap.inr ℂ E X)‖ ≤ 1 / 64 + C * O.dBeta :=
      (norm_add_le _ _).trans (add_le_add (op j).self_norm.2 hRem)
    have hProj := (ContinuousLinearMap.opNorm_comp_le P _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hSum)
    exact (norm_add_le _ _).trans (by linarith only [hCarry j, hProj, hCold])

end TiltedIsing.Impl.RG
