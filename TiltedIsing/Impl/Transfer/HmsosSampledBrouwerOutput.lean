-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
public import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerMemberBounds

/-! # The sampled output of the selected Brouwer history -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG

/-- The signed member construction at a Brouwer point retains the
history solved at that point. The initial quartic equality comes from
the certified initial jet. The tuned dispersion and prescribed zeros
are those of the same selected chart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_brouwerHistoryInputs
    [LinearOrder FieldOccurrence]
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    (t : Q × DressedSourceParameter S.s.val S.b.val) {M : ℝ}
    (hSize : physicalChartParameterNorm t.2.val ≤ M * coefficientRgMovingScale MP.Cd MP.cd β)
    (U : JetKernel (A.cutoff t).shell.p) (t₀ δ : ℝ) (x : SourceCriticalCoordinates)
    (hρ : 0 ≤ MP.ρ) :
    let D := A.cutoff t
    let V := coefficientRgCompensatedInitialInteraction U S.s.val t.2.val
    let w := (A.weight t).val.toLiquidHoneycombWeights
    let K := S.familyAt (A.weight t) MP.s₀ MP.bStar hs hb
    let P := sourceFastSetup (S.exactZero (A.weight t)).toFast (A.parameter t)
    let H := sourceCriticalHistoryOfCoordinates t₀ x
    let Inputs := CoefficientRgSampledMatchedHistoryInputs MP D V t₀ δ
      (coefficientRgMovingScale MP.Cd MP.cd β) x
    Inputs →
    (∀ x', ‖x'‖ ≤ MP.ρ →
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t₀ x') →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
        (sourceCriticalHistoryOfCoordinates t₀ x') → x' = x) →
    (Inputs → ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K) →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.flow.history = H ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K ∧
      CoefficientRgSampledTunedOutput F β hβ ξ hξ MP t.1.val MP.Cd MP.cd (A.deviationBound * M) w P := by
  intro D V w K P H Inputs hHistory hUnique hBuild
  have hQuartic := congrArg (fun a : JetLocalCoefficients => a.quartic.re) hHistory.initial
  have hQuarticZero : H.lambda 0 = t₀ := criticalHistoryQuartic_zero t₀ x.2.2
  refine A.tunedOutput_of_certifiedHistory hs hb t hSize U H ?_ ?_ (hBuild hHistory)
  · simpa only [sourceCriticalPrescribedHistory, Complex.ofReal_re] using hQuartic
  · intro H' hInitialQuartic hr hsmall hStep
    exact sampledHistory_unique_of_coordinateContraction D V hρ hUnique H' (hInitialQuartic.trans hQuarticZero) hr hsmall hStep

end TiltedIsing.Impl.Transfer
