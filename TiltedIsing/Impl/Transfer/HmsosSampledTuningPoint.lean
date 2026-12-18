-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledBrouwerOutput
public import TiltedIsing.Impl.Transfer.HmsosSampledChartContinuity
import Mathlib.Tactic

/-! # Certification of the selected signed Brouwer point -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Certify the actual matched member at a solved Brouwer point. Its signed
first step uses the selected family's reindexed rows at the point's weight
and parameter. The output retains the solved history, `U + J_y` and the
prescribed-zero symbol, with the chart's order-three deviation bound
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_selectedBrouwerPoint
    [LinearOrder FieldOccurrence]
    {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (MP : CoefficientRgMatchedFlowParameters)
    (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    (t : Q × DressedSourceParameter S.s.val S.b.val)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+)
    (packing : Dimers.PlaneHoneycombMatching) (hc : 1 ≤ MP.c.val)
    (x : SourceCriticalCoordinates) (δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2)
    (hr : MP.rDecay = criticalHistoryExponent) (hρ : 0 ≤ MP.ρ)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ) {M : ℝ}
    (hGeom : (3 * (S.constants.scale / S.s.val) + 1) * M ≤ MP.C) :
    let D := A.cutoff t
    let v := A.weight t
    let w := v.val.toLiquidHoneycombWeights
    let E := S.exactZero v
    let K := S.familyAt v MP.s₀ MP.bStar hs hb
    let y : DressedSourceParameter MP.s₀.val MP.bStar :=
      ⟨t.2.val, by rw [← hs, ← hb]; exact t.2.property⟩
    let d := coefficientRgMovingScale MP.Cd MP.cd β
    physicalChartParameterNorm t.2.val ≤ M * d →
    S.constants.scale = firstStepFamilyMovingSupportConstant E.source * E.s₀.val →
    firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure w / 32 →
    ∀ (hp : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 S.sites y)
        MP.a MP.c ≠ ⊤),
    let U := (movingFirstStepPhysicalInteraction split L packing K y S.sites MP.a MP.c MP.r
      D.shell.p hp hK).toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U S.s.val t.2.val
    let t₀ := (U.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
    let H := sourceCriticalHistoryOfCoordinates t₀ x
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ →
    δ ≤ d → MP.C * d ^ 2 < 1 →
    CoefficientRgSampledMatchedHistoryInputs MP D V t₀ δ d x →
    (∀ x', ‖x'‖ ≤ MP.ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t₀ x') →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
        (sourceCriticalHistoryOfCoordinates t₀ x') → x' = x) →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.flow.history = H ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K ∧
      CoefficientRgSampledTunedOutput F β hβ ξ hξ MP t.1.val MP.Cd MP.cd (A.deviationBound * M) w
        (sourceFastSetup E.toFast (A.parameter t)) := by
  intro D v w E K y d hSize hSupport hMargin hp hK U V t₀ H hEndpoint hδd hSmall hMatch hUnique
  have hCoeff : 0 ≤ 3 * (S.constants.scale / S.s.val) + 1 := by
    positivity [S.constants.scale_pos, S.s.property]
  have hGeometry := (A.physical.matchedGeometry_le_of_support t).trans (mul_le_mul_of_nonneg_left hSize hCoeff)
  have hGeomRate := mul_le_mul_of_nonneg_right hGeom (hδ.trans hδd)
  rw [mul_assoc] at hGeomRate
  have hGeometry' := hGeometry.trans hGeomRate
  apply A.tunedOutput_of_brouwerHistoryInputs hs hb t hSize U t₀ δ x hρ hMatch hUnique
  intro hHistory
  have hV : coefficientRgCompensatedInitialInteraction U MP.s₀.val t.2.val = V := by
    exact congrArg (fun scale : ℝ => coefficientRgCompensatedInitialInteraction U scale t.2.val)
      (congrArg Subtype.val hs).symm
  exact A.physical.member_of_selectedHistory MP hs hb t split L packing hc x δ hδ hδε hr ε κ hε hκ
    hSupport hMargin hp hK (hV.symm ▸ hEndpoint) hδd hSmall hGeometry' (hV.symm ▸ hHistory)

end TiltedIsing.Impl.Transfer
