-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningPoint
import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerHistorySolve
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # The compensated endpoint budget at the solved tuning point -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A signed outer-chart endpoint bound and the Brouwer displacement
bound give the compensated half-chart budget for that very solution.
The member rate may absorb the uniform compensation cost. Enlarging
that rate preserves the solved history and the prescribed zeros
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_solvedPoint_and_seedBudget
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
    (x : SourceCriticalCoordinates) (dSolve : ℝ) (hSolve : 0 ≤ dSolve)
    (hr : MP.rDecay = criticalHistoryExponent) (hρ : 0 ≤ MP.ρ)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ) {M : ℝ}
    (hM : 0 < M) (hGeom : (3 * (S.constants.scale / S.s.val) + 1) * M ≤ MP.C) :
    let D := A.cutoff t
    let v := A.weight t
    let w := v.val.toLiquidHoneycombWeights
    let E := S.exactZero v
    let K := S.familyAt v MP.s₀ MP.bStar hs hb
    let y : DressedSourceParameter MP.s₀.val MP.bStar :=
      ⟨t.2.val, by rw [← hs, ← hb]; exact t.2.property⟩
    let d := coefficientRgMovingScale MP.Cd MP.cd β
    physicalChartParameterNorm t.2.val ≤ M * dSolve →
    S.constants.scale = firstStepFamilyMovingSupportConstant E.source * E.s₀.val →
    firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure w / 32 →
    ∀ (hp : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 S.sites y)
        MP.a MP.c ≠ ⊤),
    let E₀ := movingFirstStepPhysicalInteraction split L packing K y S.sites MP.a MP.c MP.r
      D.shell.p hp hK
    let U := E₀.toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U S.s.val t.2.val
    let t₀ := (U.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
    let H := sourceCriticalHistoryOfCoordinates t₀ x
    conditionalRGInfraredEndpointNorm ε S.s κ
      E₀.kernel ≤ ENNReal.ofReal dSolve →
    (2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * dSolve ≤ d →
    d ≤ MP.ε ^ 2 → MP.C * d ^ 2 < 1 →
    CoefficientRgSampledMatchedHistoryInputs MP D V t₀ dSolve dSolve x →
    (∀ x', ‖x'‖ ≤ MP.ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t₀ x') →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
        (sourceCriticalHistoryOfCoordinates t₀ x') → x' = x) →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.flow.history = H ∧
      O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K ∧
      CoefficientRgSampledTunedOutput F β hβ ξ hξ MP t.1.val MP.Cd MP.cd (A.deviationBound * M) w
        (sourceFastSetup E.toFast (A.parameter t)) := by
  intro D v w E K y d hSize hSupport hMargin hp hK E₀ U V t₀ H hSeed hBudget hδε hSmall hHistory hUnique
  let f := 2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M
  have hf : 1 ≤ f := by
    have hPow := Real.rpow_nonneg ε.property.1.le (-(2 : ℝ))
    dsimp [f]
    nlinarith only [mul_nonneg hPow hM.le]
  have hSolve' : dSolve ≤ f * dSolve := by
    simpa using mul_le_mul_of_nonneg_right hf hSolve
  have hd : dSolve ≤ d := hSolve'.trans hBudget
  have hδ : 0 ≤ f * dSolve := hSolve.trans hSolve'
  have hS : D.shell.dStar = S.s := (A.physical_chart t).1.trans (S.s_eq v)
  have hHalf : (criticalHalfCutoff D).shell.dStar.val = S.s.val / 2 := by
    change D.shell.dStar.val / 2 = S.s.val / 2
    rw [hS]
  have hy : ‖t.2.val.1‖ ≤ M * dSolve :=
    ((norm_fst_le _).trans (physicalChartParameter_norm_le_chartNorm _)).trans hSize
  have hOrdered : conditionalRGInfraredEndpointNorm ε S.s κ (coefficientRgJetKernelOrdered U) ≤
      conditionalRGInfraredEndpointNorm ε S.s κ E₀.kernel := by
    dsimp only [U]
    unfold conditionalRGInfraredEndpointNorm
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn : 2 ≤ n ∧ Even n
    · simp only [hn, coefficientRgJetKernelOrdered, E₀.toJetKernel_zeroJets n hn.1, le_refl]
    · simp only [hn, dite_false, le_refl]
  have hV := coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le
    ε S.s (criticalHalfCutoff D).shell.dStar κ hHalf U t.2.val hSolve hM.le (hOrdered.trans hSeed) hy
  exact A.tunedOutput_of_selectedBrouwerPoint MP hs hb t split L packing hc x (f * dSolve) hδ
    (hBudget.trans hδε) hr hρ ε κ hε hκ hGeom
    (hSize.trans (mul_le_mul_of_nonneg_left hd hM.le)) hSupport hMargin hp hK hV hBudget hSmall
    (hHistory.mono_rates hSolve hSolve' hSolve hd) hUnique

end TiltedIsing.Impl.Transfer
