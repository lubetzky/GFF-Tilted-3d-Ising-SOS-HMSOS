-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses

/-!
# `thm:matched-bulk-flow` uniformly on compact weight sets

The providers of the matched class (`prop:fixed-zero-tuning`, the completion local limit,
clause (ii) of `thm:coefficient-rg`) apply `thm:matched-bulk-flow` at weights that move with `β`:
the tuned weights `ω(ρ, β)` (Proposition 5.40 [`prop:fixed-zero-tuning`]) and the canonical weights of the law. They need
the constants of the theorem (`CoefficientRgMatchedFlowParameters`: `Cd, cd, C, s₀, b⋆, κ, ρ, ε,
a, c, r`) and the threshold `β₀` uniformly on a compact liquid weight set. This file states that
node, `MatchedBulkFlowUniformStatement`, the analogue for the matched flow, and its
consequence `MatchedBulkFlowUniformStatement.exists_parameters` (the per-weight form that
`MatchedBulkFlowStatement.exists_parameters` also gives).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- **`thm:matched-bulk-flow` uniformly on a compact liquid weight set**. For the
temperature-indexed coefficient family `F` and a compact set `W` of liquid weights there are
constants `MP` (`d_β`'s `Cd, cd`, the estimate constant `C`, the outer scale `s₀`, the parameter
radius `b⋆`, the tree-norm parameters `κ, ρ`, the smallness parameter `ε`, the anchored-norm
parameters `a, c, r`) and a threshold `β₀`, both fixed before `β`, such that for every `β ≥ β₀`,
every `ξ` and every `w ∈ W` there is a matched-flow output which is a member of the matched class
at `MP` with weights `w` (`IsMatchedFlowMember`; the moving first-step family of `w` is a witness
of its tie). -/
def MatchedBulkFlowUniformStatement [LinearOrder FieldOccurrence] : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet),
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ w ∈ W.weights,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w

/-- The uniform node gives, at one weight, the per-weight parameter form (`W = {w}`), the same
conclusion as `MatchedBulkFlowStatement.exists_parameters`. -/
theorem MatchedBulkFlowUniformStatement.exists_parameters [LinearOrder FieldOccurrence]
    (h : MatchedBulkFlowUniformStatement) (w : LiquidHoneycombWeights)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) :
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w := by
  obtain ⟨MP, β₀, hβ₀, hβ⟩ :=
    h F ⟨{w}, by simpa only [Set.image_singleton] using isCompact_singleton⟩
  exact ⟨MP, β₀, hβ₀, fun β hβ₀β hβr ξ hξ => hβ β hβ₀β hβr ξ hξ w rfl⟩

/-- **The weight pin sits on the tie's family, not on `MP`**: a member
at `MP` with weights `w` has a moving family whose weights are `w`. Since the family is a witness
chosen per `(β, ξ, w)`, members at one `MP` may have different weights. -/
theorem CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMember.exists_family_weights
    [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {D : AdaptedInfraredCutoffData} {O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (h : O.IsMatchedFlowMember MP F β hβ ξ hξ w) :
    ∃ (Cf : FirstStepFamilyConstants)
      (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf),
      Kf.weights = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, Cf, Kf, htie⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := htie
  exact ⟨Cf, Kf, hw⟩

/-- **A member of the matched class at `MP` with an explicit moving family `(Cf, Kf)`**: the
conjuncts of `IsMatchedFlowMember` with the tie's family given. `IsMatchedFlowMember` is exactly
`∃ Cf Kf, IsMatchedFlowMemberWith MP Cf Kf …` (`isMatchedFlowMember_iff_exists_with`). -/
def CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMemberWith [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) (Cf : FirstStepFamilyConstants)
    (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf)
    {D : AdaptedInfraredCutoffData} (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) : Prop :=
  O.beta = β ∧ O.dispersionWeights = w ∧
    O.movingConstant = MP.Cd ∧ O.movingExponent = MP.cd ∧
    O.epsilon = MP.ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
    O.UniformBounds MP.C MP.rDecay ∧
    O.FreeDifferentialIsGradient ∧
    O.FlowIsCausal ∧
    O.flow.dispersion = O.dispersion ∧
    O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
    O.ShellMatched ∧
    O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r Cf Kf

theorem CoefficientRgMatchedBulkFlowOutput.isMatchedFlowMember_iff_exists_with
    [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {D : AdaptedInfraredCutoffData} (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) :
    O.IsMatchedFlowMember MP F β hβ ξ hξ w ↔
      ∃ (Cf : FirstStepFamilyConstants)
        (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf),
        O.IsMatchedFlowMemberWith MP Cf Kf F β hβ ξ hξ w := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Cf, Kf, h14⟩
    exact ⟨Cf, Kf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨Cf, Kf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Cf, Kf, h14⟩

/-- In a member with explicit family, the family carries the member's weights. -/
theorem CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMemberWith.family_weights
    [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {Cf : FirstStepFamilyConstants}
    {Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf}
    {D : AdaptedInfraredCutoffData} {O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (h : O.IsMatchedFlowMemberWith MP Cf Kf F β hβ ξ hξ w) : Kf.weights = w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htie⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := htie
  exact hw

end TiltedIsing.Impl.RG

/-!
## `MatchedBulkFlowUniformStatement`

```lean
def MatchedBulkFlowUniformStatement [LinearOrder FieldOccurrence] : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet),
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ w ∈ W.weights,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w
```

* Source: Theorem 5.29 [`thm:matched-bulk-flow`] (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]); uniformity on a
  compact weight set: §5.5.2 [`sec:finite-volume-sources`] (proof of Theorem 5.39 [`thm:canonical-local-limit`]: "The shell, endpoint and normalization bounds are uniform on compact
  liquid weight sets."), §5.5.3 [`sec:fixed-sector-limit`] ("All estimates below are uniform on a fixed compact subset of the open density simplex and on the allowed bounded-shape tori"), Proposition 5.40 [`prop:fixed-zero-tuning`] ("The constants are uniform"), the proof of Proposition 5.40 [`prop:fixed-zero-tuning`] (the moving first integration
  and the critical data "apply jointly to these weights and `y`: fast denominators,
  differentials and endpoint reserves have common bounds").
* Quantifier order: `F, W` → `MP, β₀` → `β, hβ, ξ, hξ, w ∈ W` → `D, O`.
* Constant dependence: the scalars `MP` and `β₀` depend on `F, W` only. The moving first-step
  family of the tie (`Cf, Kf`) is existential inside `IsMatchedFlowMember`, per `(β, ξ, w)`; it is
  the family of the weights `w` (its weights and scale are pinned to `w` by the tie).
* Premises: none (`W` is a compact set of liquid weights, `CoefficientRgCompactLiquidWeightSet`).
* Relation to the literal node: both give the per-weight form (`….exists_parameters`, compiled).
  The literal `MatchedBulkFlowStatement` fixes its family `Kf` before `β₀` at the fixed weights
  (stronger in that position); the uniform node does not claim that, and neither is weakened to
  obtain the other.
* Used by: `CoefficientRgCompletionFirstIntegrationStatement` (as a conjunct, the supply of the
  matched class to the providers), whose providers (`CoefficientRgCompletionLocalLimitStatement`,
  `CoefficientRgFixedZeroTuningStatement`, `CoefficientRgStatement` (ii)) state `∃ MP` before `β₀`
  for weights moving with `β`.
-/
