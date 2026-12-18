-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalBlocks
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfOperator
import Mathlib.Tactic

/-! # Uniform counted shell operators at the independent source weight -/

public section

namespace TiltedIsing.Impl.RG

/-- The common bound, spatial reserve and degree threshold are chosen
before the selected member. The four maps consist of exact signed
self, contact, nonmarginal and centered quadratic columns, and have the
ordinary endpoint factor in both branching bounds
(Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceShellOperators_uniform_degree_before_endpointBound
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 1 ≤ L) :
    ∃ κ₀ > 0, ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
    ∀ {c₁ cΓ C : ℝ}, 0 ≤ cΓ →
    ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ {A : ℝ}, 0 ≤ A → ∃ Cstep ≥ 1,
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
    (∀ j, HmsosSampledCenteredSourceShell D j (sourceRGPairing D O.normalizedShells j) κ c₁ cΓ C L) →
    (∀ j, let s := infraredScale D.shell j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κ ρ s ∧ (V.normAt κ ρ s).toReal ≤ A * O.dBeta) →
    ∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ ρ Cstep j) := by
  obtain ⟨κ₀, hκ₀, hbranch⟩ :=
    hmsosSampledOneSourceRemainderBranchOperator_of_uniformShellRows hM hJ (zero_le_one.trans hL)
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle c₁ cΓ C hΓ
  obtain ⟨B, hB, hbranch⟩ := hbranch hκ hκle
  obtain ⟨ρself, hρself, Cself, _, hself⟩ :=
    hmsosSampledOneSourceSelfBlocks_of_causalShellBounds (c₁ := c₁) hκ hΓ
  refine ⟨max ρself (20 * Real.sqrt cΓ), hρself.trans_le (le_max_left _ _), ?_⟩
  intro ρ hρ A hA
  have hρmin : ρself ≤ ρ := (le_max_left _ _).trans hρ
  have hρpos := hρself.trans_le hρmin
  have hdeg : 16 * Real.sqrt cΓ ≤ ρ := by
    have := (le_max_right ρself (20 * Real.sqrt cΓ)).trans hρ
    linarith [Real.sqrt_nonneg cΓ]
  let b₀ := (c₁ / cΓ) * A
  let b₁ := 2 * (c₁ / cΓ) * A / ρ ^ 2
  let b₂ := (2 * (2 * L ^ 4 * (4 * L + 2) / ρ ^ 2) * (max C c₁ / cΓ) * A) *
    (4 * Real.exp 1 * Real.sqrt 2)
  let Cloc := 5 * (2 * b₀ + b₁ + b₂)
  let Crem := 5 * (2 * (B * (c₁ / cΓ) * A * ρ ^ 2) + 2 * B * (c₁ / cΓ) * A +
    (2 * B * (max C c₁ / cΓ) * A) * (4 * Real.exp 1 * Real.sqrt 2))
  let Cstep := max 1 (max Cself (max Cloc Crem))
  refine ⟨Cstep, le_max_left _ _, ?_⟩
  intro D hDM hDJ hCut κFlow ρFlow K O hflow hnorm hnormSmall hsmall hShell H hV j
  have hd : 0 ≤ O.dBeta := by
    rw [O.dBeta_eq]
    positivity [O.movingConstant_pos]
  have hCs : Cself ≤ Cstep := (le_max_left _ _).trans (le_max_right _ _)
  have hCl : Cloc ≤ Cstep := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCr : Crem ≤ Cstep := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨S, U, hS, hSL, hSR, hzero⟩ := hself ρ hρmin O hflow hnorm hnormSmall hShell
  have hs : infraredScale D.shell j ≤ 1 := (infraredScale_le_dStar D.shell j).trans hCut
  obtain ⟨V, hVnorm, hVsum⟩ := hmsosSampledOneSourceLocalBranchOperator_of_budget
    O hflow hnorm hnormSmall j hρpos hdeg hsmall hA hL (H j) hs (hV j).1 (hV j).2
  obtain ⟨contact, column, T, hT, hc, hnc, hqc, _, hTsum⟩ :=
    hbranch D hDM hDJ hCut O hflow hnorm hnormSmall hρpos hdeg hsmall hA j (H j) (hV j).1 (hV j).2
  refine ⟨{
    selfLocal := S j
    selfRemainder := U j
    branchLocal := V
    branchRemainder := T
    contact := contact
    column := column
    self_norm := ⟨(hS j).1.trans hCs, (hS j).2⟩
    branch_norm := ⟨?_, hT.trans (mul_le_mul_of_nonneg_right hCr hd)⟩
    self_zero := hzero j
    self_local_sum := hSL j
    self_rem_sum := hSR j
    branch_local_sum := hVsum
    branch_contact := hc
    branch_nonmarginal := hnc
    branch_quadratic := hqc
    branch_rem_sum := hTsum }⟩
  apply hVnorm.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCl hd

/-- The uniform shell operators, with the degree threshold selected
after the ordinary endpoint bound has been specified. -/
theorem hmsosSampledOneSourceShellOperators_uniform_of_shellRows
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 1 ≤ L) :
    ∃ κ₀ > 0, ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
    ∀ {c₁ cΓ C A : ℝ}, 0 ≤ cΓ → 0 ≤ A →
    ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∃ Cstep ≥ 1,
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
    (∀ j, HmsosSampledCenteredSourceShell D j (sourceRGPairing D O.normalizedShells j) κ c₁ cΓ C L) →
    (∀ j, let s := infraredScale D.shell j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κ ρ s ∧ (V.normAt κ ρ s).toReal ≤ A * O.dBeta) →
    ∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ ρ Cstep j) := by
  obtain ⟨κ₀, hκ₀, hchoose⟩ :=
    hmsosSampledOneSourceShellOperators_uniform_degree_before_endpointBound hM hJ hL
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle c₁ cΓ C A hΓ hA
  obtain ⟨ρ₀, hρ₀, hOps⟩ := hchoose hκ hκle (c₁ := c₁) (C := C) hΓ
  exact ⟨ρ₀, hρ₀, fun ρ hρ => hOps ρ hρ hA⟩

end TiltedIsing.Impl.RG
