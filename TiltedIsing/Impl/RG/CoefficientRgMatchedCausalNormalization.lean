-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform
import Mathlib.Tactic

/-! # Causal normalization on the matched bulk carrier -/

public section

namespace TiltedIsing.Impl.RG

/-- The causal normalization data used by the last-mode formula (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The scalar constant is a parameter supplied by the uniform matched
flow, and the history and endpoint are those of this bulk output. -/
@[expose] def CoefficientRgMatchedBulkFlowOutput.HasCausalNormalization
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) (C : ℝ) : Prop :=
  SourceCriticalForwardStep
    (sourceSampledCausalCriticalBeta D O.initialInteraction) O.flow.history ∧
  O.referenceNormalization =
    (criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)).Z ∧
  ∀ j, |O.referenceNormalization (j + 1) / O.referenceNormalization j - 1| ≤
    C * O.dBeta ^ 2

/-- Project the causal recursion and the common ratio estimate from the matched
flow data. The history equality in the causal witness identifies its reference
normalization with the one computed from the output's quartic history. -/
theorem CoefficientRgMatchedBulkFlowOutput.hasCausalNormalization_of_flowIsCausal
    {D : AdaptedInfraredCutoffData} {κ ρ C rDecay : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hcausal : O.FlowIsCausal) (hbound : O.UniformBounds C rDecay) :
    O.HasCausalNormalization C := by
  obtain ⟨t, x, -, hstep, -, hhistory, -, hZ, -, -, -⟩ := hcausal
  exact ⟨hhistory ▸ hstep, hhistory ▸ hZ, hbound.2.2.2⟩

/-- Every selected member of the compact-uniform matched class uses the same
ratio constant, namely the constant in the shared parameter record. -/
theorem CoefficientRgMatchedBulkFlowOutput.IsMatchedFlowMember.hasCausalNormalization
    [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {D : AdaptedInfraredCutoffData} {O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (h : O.IsMatchedFlowMember MP F β hβ ξ hξ w) :
    O.HasCausalNormalization MP.C := by
  obtain ⟨-, -, -, -, -, -, -, hbound, -, hcausal, -⟩ := h
  exact O.hasCausalNormalization_of_flowIsCausal hcausal hbound

/-- The scalar jet in the quadratic-normalization logarithm is the increment of
the recorded normalization ratio (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.HasCausalNormalization.ratio_eq_scalarJet
    {D : AdaptedInfraredCutoffData} {κ ρ C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (h : O.HasCausalNormalization C) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    O.referenceNormalization (j + 1) / O.referenceNormalization j - 1 = R.z (j + 1) := by
  dsimp only
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  have hZ : O.referenceNormalization = R.Z := h.2.1
  have hn : R.Z j ≠ 0 := by rw [← hZ]; exact (O.referenceNormalization_pos j).ne'
  change O.referenceNormalization (j + 1) / O.referenceNormalization j - 1 = R.z (j + 1)
  rw [hZ, (R.step j).2]
  field_simp
  ring

/-- The normalization of the critical flow field is the same causal normalization
as the one recorded on its matched bulk output. -/
theorem CoefficientRgMatchedBulkFlowOutput.HasCausalNormalization.flow_eq
    {D : AdaptedInfraredCutoffData} {κ ρ C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (h : O.HasCausalNormalization C) :
    O.flow.referenceNormalization =
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)).Z :=
  O.referenceNormalization_eq_flow.symm.trans h.2.1

/-- Forget the other uniform estimates after obtaining the compact-uniform
matched member. Its normalization and its decay parameter use the shared
constants, as required in the last-mode formula (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem matchedCausalNormalization_of_matchedBulkFlowUniform
    [LinearOrder FieldOccurrence] (h : MatchedBulkFlowUniformStatement)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ w ∈ W.weights,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w ∧
          O.HasCausalNormalization MP.C ∧
          O.dBeta = MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ)) := by
  obtain ⟨MP, β₀, hpos, hflow⟩ := h F W
  refine ⟨MP, β₀, hpos, fun β hle hβ ξ hξ w hw => ?_⟩
  obtain ⟨D, O, hO⟩ := hflow β hle hβ ξ hξ w hw
  refine ⟨D, O, hO, hO.hasCausalNormalization, ?_⟩
  obtain ⟨hβ', -, hCd, hcd, -⟩ := hO
  rw [O.dBeta_eq, hCd, hcd, hβ']

/-! ## Statement

`CoefficientRgMatchedBulkFlowOutput.HasCausalNormalization` above describes Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`] on the matched output:

* The recursion uses the initial bulk interaction and matched history, with the outgoing readout on the
  half chart, as in `FlowIsCausal`. The reference recursion uses the same quartics.
* The equality with its `Z` ties the recorded normalization to that recursion.
* The ratio estimate uses the constant `C` supplied by `UniformBounds`. In the
  compact-uniform theorem, `MP.C > 0` is chosen before β, ξ and the weight. Neither
  the volume nor the twist enters these bulk data.

These projections are conditional on the matched-member conclusions. The full
existence of such members is the separate `MatchedBulkFlowUniformStatement`.
-/

end TiltedIsing.Impl.RG
