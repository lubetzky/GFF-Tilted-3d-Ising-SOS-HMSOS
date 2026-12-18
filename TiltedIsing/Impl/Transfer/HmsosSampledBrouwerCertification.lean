-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningChart
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalCertification
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedHistorySolve
import Mathlib.Tactic

/-! # Certification at the sampled fixed-zero matching point -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped ENNReal

/-- A causal member of the compensated kernel has the solved history
whenever the small forward solution with its initial quartic is unique.
The initial quartic is recovered from its actual half-chart jet. -/
private theorem sampledMember_history_eq_of_unique
    {D : AdaptedInfraredCutoffData} {κ ρ ε : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (hCausal : O.FlowIsCausal) (hSmall : SourceCriticalHistorySmall O.flow.history ε ρ)
    (H : SourceCriticalHistory)
    (hQuartic : ((O.initialInteraction.localReadout
      (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re) = H.lambda 0)
    (hUnique : ∀ H', H'.lambda 0 = H.lambda 0 → SourceCriticalHistoryReal H' →
      SourceCriticalHistorySmall H' ε ρ →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D O.initialInteraction) H' → H' = H) :
    O.flow.history = H := by
  obtain ⟨t, x, hReal, hStep, hFirst, hHistory, -⟩ := hCausal
  refine hUnique O.flow.history ?_ (hHistory.symm ▸ hReal) hSmall (hHistory.symm ▸ hStep)
  have he := congrArg (fun a : JetLocalCoefficients => a.quartic.re) hFirst
  have he' : (sourceCriticalHistoryOfCoordinates t x).lambda 0 =
      (O.initialInteraction.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re := by
    simpa only [sourceCriticalPrescribedHistory, Complex.ofReal_re] using he.symm
  exact (congrArg (fun H' => H'.lambda 0) hHistory).trans (he'.trans hQuartic)

/-- The Banach solution is also unique on the history carrier, where
membership records its smallness. Thus the certification can keep the
history found at the Brouwer point (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sampledHistory_unique_of_coordinateContraction
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    {x : SourceCriticalCoordinates} {t ε ρ : ℝ} (hρ : 0 ≤ ρ)
    (hUnique : ∀ x', ‖x'‖ ≤ ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
        (sourceCriticalHistoryOfCoordinates t x') → x' = x) :
    ∀ H, H.lambda 0 = t → SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
      H = sourceCriticalHistoryOfCoordinates t x := by
  intro H ht hReal hSmall hStep
  obtain ⟨x', hx', hq, hl⟩ := (criticalFlowHistory_inBall_iff_coordinates H t hρ).mp
    ⟨ht, hSmall.2.1, hSmall.2.2.1⟩
  have he : H = sourceCriticalHistoryOfCoordinates t x' := by
    cases H
    cases hq
    cases hl
    rfl
  subst H
  exact congrArg (sourceCriticalHistoryOfCoordinates t) (hUnique x' hx' hReal hStep)

/-- At the selected density and matching parameter, the certified member
has the same compensated interaction and history. Its own physical chart
gives the prescribed zeros and uniform deviation bound. The compensated
member and the chart point are retained in the conclusion for the 
last-mode certificate (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_certifiedHistory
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
    (U : JetKernel (A.cutoff t).shell.p) (H : SourceCriticalHistory) :
    let D := A.cutoff t
    let V := coefficientRgCompensatedInitialInteraction U S.s.val t.2.val
    let w := (A.weight t).val.toLiquidHoneycombWeights
    let K := S.familyAt (A.weight t) MP.s₀ MP.bStar hs hb
    let P := sourceFastSetup (S.exactZero (A.weight t)).toFast (A.parameter t)
    (V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re = H.lambda 0 →
    (∀ H', H'.lambda 0 = H.lambda 0 → SourceCriticalHistoryReal H' →
      SourceCriticalHistorySmall H' MP.ε MP.ρ →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H' → H' = H) →
    (∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K) →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.flow.history = H ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K ∧
      CoefficientRgSampledTunedOutput F β hβ ξ hξ MP t.1.val MP.Cd MP.cd (A.deviationBound * M) w P := by
  intro D V w K P ht hUnique hMember
  obtain ⟨O, hO, hV, hTie⟩ := hMember
  have hCausal : O.FlowIsCausal := hO.2.2.2.2.2.2.2.2.2.1
  have hε : O.epsilon = MP.ε := hO.2.2.2.2.1
  have hSmall : SourceCriticalHistorySmall O.flow.history MP.ε MP.ρ :=
    hε ▸ O.flow.smallness.2
  have hInteraction : O.initialInteraction = V := hV
  rw [← hInteraction] at ht hUnique
  have hHistory := sampledMember_history_eq_of_unique O hCausal hSmall H ht hUnique
  exact ⟨O, hO, hHistory, hV, hTie, A.tunedOutput_of_member t O hSize hO⟩

end TiltedIsing.Impl.Transfer
