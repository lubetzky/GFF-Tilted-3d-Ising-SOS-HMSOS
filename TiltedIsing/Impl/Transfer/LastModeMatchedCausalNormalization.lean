-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeCausalNormalization
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation

/-! # Causal readouts of the selected matched bulk flow -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers

/-- Read the causal recursion, normalization and interaction from the same
selected bulk history (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalReadouts_of_flowIsCausal
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (hcausal : M.bulk.FlowIsCausal) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let H := M.bulk.flow.history
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let P := sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))
    SourceCriticalHistoryReal H ∧
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H ∧
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 ∧
    M.bulk.referenceNormalization = R.Z ∧
    M.bulk.normalizedShells = criticalCausalShells Dh full R.z R.Z false ∧
    M.bulk.prescribedHistory = criticalOuterHistory P ∧
    ∀ j, M.bulk.flow.action.action j =
      coefficientRgSampledIntegratedAction D M.bulk.normalizedShells M.bulk.prescribedHistory V j := by
  obtain ⟨_, _, hreal, hstep, hinit, hhistory, _, hZ, hshell, hprescribed, haction⟩ := hcausal
  dsimp only
  rw [hhistory]
  exact ⟨hreal, hstep, hinit, hZ, hshell, hprescribed, haction⟩

/-- The selected matched flows supply a common ratio bound with the matching
constant fixed before temperature (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalNormalization_of_uniformMatchedBounds
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (MP : CoefficientRgMatchedFlowParameters)
    (hmatched : ∀ᶠ β : ℝ in Filter.atTop, ∀ hβ : β ∈ D.betaRange,
      ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        let M := matched β hβ ξ hξ w hw
        M.bulk.FlowIsCausal ∧ M.bulk.UniformBounds MP.C MP.rDecay) :
    LastModeCausalNormalization matched := by
  refine ⟨MP.C, MP.C_pos, ?_⟩
  filter_upwards [hmatched] with β hβ hmem ξ hξ w hw
  let M := matched β hmem ξ hξ w hw
  obtain ⟨hcausal, hbounds⟩ := hβ hmem ξ hξ w hw
  obtain ⟨_, hstep, _, hZ, _, _, _⟩ := M.causalReadouts_of_flowIsCausal hcausal
  refine ⟨hstep, hZ, ?_⟩
  simpa only [(matched β hmem ξ hξ w hw).decay_eq] using hbounds.2.2.2

end TiltedIsing.Impl.Transfer
