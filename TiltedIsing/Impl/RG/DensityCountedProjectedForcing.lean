-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedProjectedBlocks
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMember
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMemorySplit
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowth

/-! # Forcing from the corrected seed in the counted projected flow -/

public section

namespace TiltedIsing.Impl.RG

local notation "E" => Fin 2 → Fin 2 → ℂ
local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic free trajectory prices the seed defect and both
interaction terms that enter the forcing bound. -/
theorem HmsosSampledOneSourceShellOperators.projectedFlow_freeDefect_of_seed
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ C Q K : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    {proj : X →L[ℂ] X} {carry : ℕ → X →L[ℂ] X}
    (hProj : ‖proj‖ ≤ 1)
    (hCoord : ∀ j (v : X) (U : SourceRGRawKernel),
      let weight := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (weight j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (weight (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    {Cseed : ℝ} {U₀ : SourceRGRawKernel}
    (A : HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta U₀)
    (hQs : Cseed ≤ Q) (hQi : C * Cseed ≤ Q) :
    let r : ℝ := 19 / 32
    let S := HmsosSampledOneSourceShellOperators.projectedFlow op proj carry
    ∃ free : ℕ → X,
      ‖A.state - free 0‖ ≤ Q * O.dBeta ∧
      (∀ j, ‖S.t j (free j) - free (j + 1)‖ ≤ Q * O.dBeta * r ^ j) ∧
      ∀ j, ‖S.b j (free j)‖ ≤ Q * O.dBeta * r ^ j := by
  intro r S
  let inr : X →L[ℂ] E × X := ContinuousLinearMap.inr ℂ E X
  have hd₀ := O.dBeta_pos.le
  have hC : 0 ≤ C := (norm_nonneg _).trans (op 0).self_norm.1
  obtain ⟨_, free, hfree₀, hfree, _, hfreeNorm⟩ := O.sourceFreeRemainderChart_of_initialState
    hCausal hNorm hNormSmall (le_refl (0 : ℝ)) hκ hρ A.bare A.bareState A.bare_coord
  have hfreeStep l : carry l (free l) = free (l + 1) := by
    apply Subtype.ext
    funext i
    exact (hCoord l (free l) _ (hfree l) i).trans (hfree (l + 1) i).symm
  have hfreeQuad l : ∀ i : SourceRGRawSourceIndex, i.1 ≠ 0 → free l i = 0 := by
    intro i hi
    rw [hfree l i, sourceFreeRemainderTrajectory_quadratic _ _ A.bare_quadratic l
      _ (by omega), mul_zero]
  have hfreeBound l : ‖free l‖ ≤ r ^ l * Cseed := by
    refine (hfreeNorm l).trans (mul_le_mul ?_ A.bare_bound (norm_nonneg _) (by positivity))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [r]) l
  have hBranch {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (l : ℕ) (L : (E × X) →L[ℂ] Y) (hL : ‖L‖ ≤ C * O.dBeta) :
      ‖L (0, free l)‖ ≤ Q * O.dBeta * r ^ l := by
    have hComp : ‖L.comp inr‖ ≤ C * O.dBeta :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) norm_inr_le_one).trans hL)
    calc
      ‖L (0, free l)‖ ≤ ‖L.comp inr‖ * ‖free l‖ :=
        (L.comp inr).le_opNorm _
      _ ≤ (C * O.dBeta) * (r ^ l * Cseed) :=
        mul_le_mul hComp (hfreeBound l) (norm_nonneg _) (mul_nonneg hC hd₀)
      _ = (C * Cseed) * O.dBeta * r ^ l := by ring
      _ ≤ Q * O.dBeta * r ^ l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQi hd₀) (by positivity)
  refine ⟨free, ?_, ?_, ?_⟩
  · rw [hfree₀]
    exact A.defect.trans (mul_le_mul_of_nonneg_right hQs hd₀)
  · intro l
    simp only [S, HmsosSampledOneSourceShellOperators.projectedFlow,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, hfreeStep l, (op l).self_zero _ (hfreeQuad l),
      zero_add, add_sub_cancel_left]
    have h := hBranch l (op l).branchRemainder (op l).branch_norm.2
    exact (proj.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hProj).trans h)
  · intro l
    simp only [S, HmsosSampledOneSourceShellOperators.projectedFlow,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, (op l).self_zero _ (hfreeQuad l), zero_add]
    exact hBranch l (op l).branchLocal (op l).branch_norm.1

set_option backward.isDefEq.respectTransparency false in
/-- Free carry preserves the quadratic seed, on which the unary self
contraction vanishes. The forcing estimate therefore uses the weighted
seed defect and one ordinary branch factor. -/
theorem HmsosSampledOneSourceShellOperators.projectedFlow_forcing
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ C Q K : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    {proj : X →L[ℂ] X} {carry : ℕ → X →L[ℂ] X}
    (hProj : ‖proj‖ ≤ 1) (hCarry : ∀ j, ‖carry j‖ ≤ 289 / 512)
    (hCoord : ∀ j (v : X) (U : SourceRGRawKernel),
      let weight := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (weight j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (weight (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hd : O.dBeta ≤ 1) (hCold : C * O.dBeta ≤ 1 / 128)
    {Cseed : ℝ} {U₀ : SourceRGRawKernel}
    (A : HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta U₀)
    (hQb : 2 * C ≤ Q) (hQs : Cseed ≤ Q) (hQi : C * Cseed ≤ Q) (j : ℕ) :
    let r : ℝ := 19 / 32
    let R : ℝ := Real.rpow 2 (-(3 / 4 : ℝ))
    let S := HmsosSampledOneSourceShellOperators.projectedFlow op proj carry
    ‖S.forcing A.state j‖ ≤ (Q * (Q + Q / (R - r)) + Q) * O.dBeta * R ^ j := by
  intro r R S
  obtain ⟨free, hInit, hDefect, hFree⟩ :=
    HmsosSampledOneSourceShellOperators.projectedFlow_freeDefect_of_seed op hProj hCoord
      hCausal hNorm hNormSmall hκ hρ A hQs hQi
  have hSeed : 0 ≤ Cseed := (norm_nonneg _).trans A.bare_bound
  have hBounds l := HmsosSampledOneSourceShellOperators.projectedFlow_bounds op hProj hCarry hd hCold l
  exact S.forcing_le_of_free_trajectory (hSeed.trans hQs) O.dBeta_pos.le (by norm_num [r])
    sampledOneSourceRate_lt (fun l => (hBounds l).2.1.trans hQb)
    (fun l => (hBounds l).2.2.2) A.state free hInit hDefect hFree j

end TiltedIsing.Impl.RG
