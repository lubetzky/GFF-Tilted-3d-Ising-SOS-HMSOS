-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningCompensation
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart
import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerHistorySolve
import TiltedIsing.Impl.Transfer.HmsosSampledTuningReality
import TiltedIsing.Impl.Transfer.HmsosSampledTuningPrefix
import Mathlib.Tactic

/-! # Solve and certify on the selected moving-weight chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Set
open scoped ENNReal

/-- A joint finite-prefix readout and the uniform forcing estimates give the
Brouwer point at any prescribed density of the selected chart. The signed
kernel used during the solve is the one certified at the output, with its
original endpoint witnesses and with the solved causal history. The member
rate includes the cost of exact Gaussian compensation (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_selectedEstimates
    [LinearOrder FieldOccurrence]
    (hBrouwer : BrouwerFixedPointInput) {C Lref : ℝ} (hC : 0 < C) (hLref : 0 < Lref) :
    ∃ M a₀ B η Cm : ℝ, 0 < M ∧ 0 < a₀ ∧ 0 < B ∧ 0 < η ∧ 0 < Cm ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a₀ * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a₀ * (B * d)) ≤ B * d) ∧
    ∀ {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
      (A : HmsosI103SampledTuningChartAt Q S)
      {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
      {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
      (MP₀ : CoefficientRgMatchedFlowParameters)
      (split : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+)
      (packing : Dimers.PlaneHoneycombMatching)
      (εdeg : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
      (d rAct eCert : ℝ),
    let MP := { MP₀ with s₀ := S.s, bStar := S.b.val }
    let X := Q × DressedSourceParameter S.s.val S.b.val
    let K (v : X) := S.familyAt (A.weight v) S.s S.b.val rfl rfl
    let dMember := coefficientRgMovingScale MP.Cd MP.cd β
    ∀ (hp : ∀ v : X, ∀ ν ν', ν ≠ ν' →
      2 * MP₀.r.val < momentumTorusDistance ((A.cutoff v).shell.p ν) ((A.cutoff v).shell.p ν'))
      (hK : ∀ v : X, anchoredKernelNorm (movingFirstStepSignedKernel split (K v) L packing 1 S.sites v.2)
          MP₀.a MP₀.c ≠ ⊤),
    let E (v : X) : RenormalizedQuasiparticleInteraction := movingFirstStepPhysicalInteraction split L packing (K v) v.2 S.sites MP₀.a MP₀.c MP₀.r
      (A.cutoff v).shell.p (hp v) (by exact hK v)
    let U (v : X) : JetKernel (A.cutoff v).shell.p := (E v).toJetKernel
    let V (v : X) : JetKernel (A.cutoff v).shell.p := coefficientRgCompensatedInitialInteraction (U v) S.s.val v.2.val
    let t (v : X) : ℝ := ((U v).localReadout (S.s.val / 2)).quartic.re
    let u := a₀ * (B * d)
    1 ≤ MP.c.val → εdeg.val = MP.ε → κ.val = MP.κ → MP.rDecay = criticalHistoryExponent →
    Cm ≤ MP.C → (3 * (S.constants.scale / S.s.val) + 1) * M ≤ MP.C →
    S.s.val / 2 ≤ η → 0 < MP.ρ → MP.ρ ≤ eCert →
    B * d ≤ eCert → eCert ≤ rAct → eCert ≤ MP.ε → u ≤ MP.ρ →
    0 < d → d ≤ 1 → B * d ≤ η → M * d < S.b.val * S.s.val → d < rAct →
    (2 + 64 * Real.rpow εdeg.val (-(2 : ℝ)) * M) * d ≤ dMember →
    dMember ≤ MP.ε ^ 2 → MP.C * dMember ^ 2 < 1 →
    (∀ v : X, S.constants.scale ≤ firstIntegrationBoundaryScale
      (A.weight v).val.toLiquidHoneycombWeights / 4) →
    (∀ v : X, S.constants.scale = firstStepFamilyMovingSupportConstant (S.exactZero (A.weight v)).source *
      (S.exactZero (A.weight v)).s₀.val) →
    (∀ v : X, firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure (A.weight v).val.toLiquidHoneycombWeights / 32) →
    (∀ v : X, (U v).FiniteAt MP.κ MP.ρ S.s.val) →
    (∀ v : X, conditionalRGInfraredEndpointNorm εdeg S.s κ (E v).kernel ≤ ENNReal.ofReal d) →
    Continuous (fun v : X => (U v).symbol 1 (jetQuadraticLabels 0) 0) →
    Continuous (fun v : X => ((U v).localReadout S.s.val |>.slope 0 0,
      (U v).localReadout S.s.val |>.slope 0 1)) →
    (∀ v : X, S.s.val⁻¹ * ‖(U v).symbol 1 (jetQuadraticLabels 0) 0‖ +
      ‖((U v).localReadout S.s.val |>.slope 0 0, (U v).localReadout S.s.val |>.slope 0 1)‖ ≤ d) →
    (∀ v : X, |t v| ≤ d) →
    (∀ v : X, |t v| + criticalFlowHistoryDecayConstant * MP.ρ ≤ eCert) →
    (∀ v : X, ∀ ε ρ : ℝ, 0 < ε → ε ≤ rAct → 0 ≤ ρ →
      CoefficientRgSampledTwoHistoryBounds
        (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (A.cutoff v) (V v) H j))
        (S.s.val / 2) ε ρ d C) →
    criticalTailConstant * (C * (d + eCert * (MP.ρ + S.s.val / 2) + eCert ^ 2)) ≤ MP.ρ / 2 →
    criticalTailConstant * (C * (eCert + S.s.val / 2 + d / eCert)) ≤ 1 / 2 →
    (∀ (v : X) (l : ℕ → ℝ) e', 0 ≤ e' → e' ≤ rAct → (∀ j, |l j| ≤ e') →
      ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (A.cutoff v) l)).z (j + 1)| ≤
        Lref * e' ^ 2) →
    (∀ (v : X) H, SourceCriticalHistorySmall H eCert MP.ρ →
      let D := A.cutoff v
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let P := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
      ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g P (V v) MP.κ MP.ρ j) →
    (∀ j : ℕ,
      let restrict : X × CoefficientRgHistoryCoordinateBall u →
          X × (Fin (j + 1) → CoefficientRgHistoryEntry) := fun p => (p.1, fun i => p.2.val i.val)
      ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
        (sourceSampledCausalCriticalBeta (A.cutoff p.1) (U p.1)
          (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
        (range restrict)) →
    ∀ ρ : Q, ∃ (y : DressedSourceParameter S.s.val S.b.val) (x : SourceCriticalCoordinates),
      let v := (ρ, y)
      let w := (A.weight v).val.toLiquidHoneycombWeights
      ∃ O : CoefficientRgSampledMatchedBulkFlowOutput (A.cutoff v) MP.κ MP.ρ,
        physicalChartParameterNorm y.val ≤ M * d ∧
        O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧
        O.flow.history = sourceCriticalHistoryOfCoordinates (t v) x ∧
        O.InitialFromCompensated (U v) S.s.val y.val ∧
        O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants (K v) ∧
        CoefficientRgSampledTunedOutput F β hβ ξ hξ MP ρ.val MP.Cd MP.cd (A.deviationBound * M) w
          (sourceFastSetup (S.exactZero (A.weight v)).toFast (A.parameter v)) := by
  obtain ⟨M, a₀, B, η, Cm, hM, ha₀, hB, hη, hCm, hPrefixBudget, solve⟩ :=
    coefficientRgSampledBrouwerHistoryInputs_of_twoHistory_and_finiteReadouts hBrouwer hC hLref
  refine ⟨M, a₀, B, η, Cm, hM, ha₀, hB, hη, hCm, hPrefixBudget, ?_⟩
  intro Q W cap extExponent extBound S A F β hβ ξ hξ MP₀ split L packing εdeg κ d rAct eCert
    MP X K dMember hp hK E U V t u hc hε hκ hr hCmMP hGeom hsη hρ hρe hBe heAct heMP huρ
    hd hd₁ hBη hSmall hAct hRate hδMP hδs hBoundary hSupport hMargin hFin hSeed hMassCont hSlopeCont
    hFirst ht hInit hTwo hMap hLip hScalar hTrees hRead ρ
  have hD (v : X) : (A.cutoff v).shell.dStar = S.s :=
    (A.physical_chart v).1.trans (S.s_eq (A.weight v))
  have hReal (v : X) := A.physical.seedReality_of_selectedRows v split L packing MP.a MP.c MP.r
    (hBoundary v) (hp v) (hK v)
  have hκpos : 0 < MP.κ := hκ ▸ κ.property
  obtain ⟨y, x, hSize, hHistory, hUnique⟩ := solve MP (fun y => A.cutoff (ρ, y))
    (fun y => U (ρ, y)) hsη hκpos hρ hρe hBe heAct heMP huρ hCmMP hd hd₁ hBη hSmall S.s_le_one
    (fun y => hD (ρ, y)) (fun y => hFin (ρ, y)) (fun y => (hReal (ρ, y)).1)
    (fun y => (hReal (ρ, y)).2.1)
    ⟨hMassCont.comp (continuous_const.prodMk continuous_id),
      hSlopeCont.comp (continuous_const.prodMk continuous_id)⟩ (fun y => hFirst (ρ, y))
    (fun y => ht (ρ, y)) hAct (fun y => hInit (ρ, y)) (fun y => (hReal (ρ, y)).2.2)
    (fun y => hTwo (ρ, y)) hMap hLip (fun y => hScalar (ρ, y)) (fun y => hTrees (ρ, y))
    (fun j => coefficientRgSampledFiniteReadout_continuousOn_densitySlice ρ j _ (hRead j))
  obtain ⟨Y, hY⟩ := y
  let y : DressedSourceParameter S.s.val S.b.val := ⟨Y, hY⟩
  let v : X := (ρ, y)
  have hHalf : infraredScale (criticalHalfCutoff (A.cutoff v)).shell 0 = S.s.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ]
    simp [infraredScale, hD v]
  have certify := A.tunedOutput_of_solvedPoint_and_seedBudget
    MP rfl rfl v split L packing hc x d hd.le hr hρ.le εdeg κ hε hκ hM hGeom hSize
    (hSupport v) (hMargin v) (hp v) (hK v) (hSeed v) hRate hδMP hδs
  rw [hHalf] at certify
  obtain ⟨O, hO, hH, hComp, hTie, hTune⟩ := certify hHistory hUnique
  exact ⟨y, x, O, hSize, hO, hH, hComp, hTie, hTune⟩

end TiltedIsing.Impl.Transfer
