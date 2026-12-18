-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOrdinaryReadouts
public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryPremise
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
import TiltedIsing.Impl.Transfer.HmsosSampledChartContinuity
import TiltedIsing.Impl.Transfer.HmsosSampledTuningReality
import TiltedIsing.Impl.RG.CoefficientRgSampledBrouwerHistorySolve
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # Solve and certify on a fixed-weight physical chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Set
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- At the common tuple, solve the sampled history on the requested
weight's quadratic-parameter ball and certify the compensated solution.
The bounds before the fibre are those of the ordinary matching problem
(Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosI103SampledFixedWeightMember_of_selectedEstimates
    [LinearOrder FieldOccurrence]
    (hBrouwer : BrouwerFixedPointInput) {C Lref : ℝ} (hC : 0 < C) (hLref : 0 < Lref) :
    ∃ M a₀ B η Cm : ℝ, 0 < M ∧ 0 < a₀ ∧ 0 < B ∧ 0 < η ∧ 0 < Cm ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a₀ * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a₀ * (B * d)) ≤ B * d) ∧
    ∀ {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
      (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
        AdaptedInfraredCutoffData)
      (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y)) (w : W)
      {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
      {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
      (MP₀ : CoefficientRgMatchedFlowParameters)
      (split : RGCoefficientSplitCertificate F β hβ ξ hξ) (L : ℕ+)
      (packing : Dimers.PlaneHoneycombMatching)
      (εdeg : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
      (d rAct eCert : ℝ),
    let MP := { MP₀ with s₀ := S.s, bStar := S.b.val }
    let X := DressedSourceParameter S.s.val S.b.val
    let A := HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hD
    let cutoff (v : X) := A.cutoff (w, v)
    let K := S.familyAt w S.s S.b.val rfl rfl
    let dMember := coefficientRgMovingScale MP.Cd MP.cd β
    ∀ (hp : ∀ v : X, ∀ ν ν', ν ≠ ν' →
      2 * MP₀.r.val < momentumTorusDistance ((cutoff v).shell.p ν) ((cutoff v).shell.p ν'))
      (hK : ∀ v : X, anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 S.sites v)
          MP₀.a MP₀.c ≠ ⊤),
    let E (v : X) : RenormalizedQuasiparticleInteraction := movingFirstStepPhysicalInteraction split L packing K v S.sites MP₀.a MP₀.c MP₀.r
      (cutoff v).shell.p (hp v) (by exact hK v)
    let U (v : X) : JetKernel (cutoff v).shell.p := (E v).toJetKernel
    let V (v : X) : JetKernel (cutoff v).shell.p := coefficientRgCompensatedInitialInteraction (U v) S.s.val v.val
    let t (v : X) : ℝ := ((U v).localReadout (S.s.val / 2)).quartic.re
    let u := a₀ * (B * d)
    1 ≤ MP.c.val → εdeg.val = MP.ε → κ.val = MP.κ → MP.rDecay = criticalHistoryExponent →
    Cm ≤ MP.C → (3 * (S.constants.scale / S.s.val) + 1) * M ≤ MP.C →
    S.s.val / 2 ≤ η → 0 < MP.ρ → MP.ρ ≤ eCert →
    B * d ≤ eCert → eCert ≤ rAct → eCert ≤ MP.ε → u ≤ MP.ρ →
    0 < d → d ≤ 1 → B * d ≤ η → M * d < S.b.val * S.s.val → d < rAct →
    (2 + 64 * Real.rpow εdeg.val (-(2 : ℝ)) * M) * d ≤ dMember →
    dMember ≤ MP.ε ^ 2 → MP.C * dMember ^ 2 < 1 →
    S.constants.scale ≤ firstIntegrationBoundaryScale w.val.toLiquidHoneycombWeights / 4 →
    S.constants.scale = firstStepFamilyMovingSupportConstant (S.exactZero w).source *
      (S.exactZero w).s₀.val →
    firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure w.val.toLiquidHoneycombWeights / 32 →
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
        (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (cutoff v) (V v) H j))
        (S.s.val / 2) ε ρ d C) →
    criticalTailConstant * (C * (d + eCert * (MP.ρ + S.s.val / 2) + eCert ^ 2)) ≤ MP.ρ / 2 →
    criticalTailConstant * (C * (eCert + S.s.val / 2 + d / eCert)) ≤ 1 / 2 →
    (∀ (v : X) (l : ℕ → ℝ) e', 0 ≤ e' → e' ≤ rAct → (∀ j, |l j| ≤ e') →
      ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (cutoff v) l)).z (j + 1)| ≤
        Lref * e' ^ 2) →
    (∀ (v : X) H, SourceCriticalHistorySmall H eCert MP.ρ →
      let D := cutoff v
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
        (sourceSampledCausalCriticalBeta (cutoff p.1) (U p.1)
          (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
        (range restrict)) →
    ∃ (y : X) (O : CoefficientRgSampledMatchedBulkFlowOutput (cutoff y) MP.κ MP.ρ),
      O.IsMatchedFlowMember MP F β hβ ξ hξ w.val.toLiquidHoneycombWeights ∧
      O.InitialFromCompensated (U y) S.s.val y.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w.val.toLiquidHoneycombWeights
        MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K := by
  obtain ⟨M, a₀, B, η, Cm, hM, ha₀, hB, hη, hCm, hPrefixBudget, solve⟩ :=
    coefficientRgSampledBrouwerHistoryInputs_of_twoHistory_and_finiteReadouts hBrouwer hC hLref
  refine ⟨M, a₀, B, η, Cm, hM, ha₀, hB, hη, hCm, hPrefixBudget, ?_⟩
  intro W cap extExponent extBound S D hD w F β hβ ξ hξ MP₀ split L packing εdeg κ d rAct eCert
    MP X A cutoff K dMember hp hK E U V t u hc hε hκ hr hCmMP hGeom hsη hρ hρe hBe heAct heMP huρ
    hd hd₁ hBη hSmall hAct hRate hδMP hδs hBoundary hSupport hMargin hFin hSeed hMassCont hSlopeCont
    hFirst ht hInit hTwo hMap hLip hScalar hTrees hRead
  have hReal (v : X) := A.seedReality_of_selectedRows (w, v) split L packing MP.a MP.c MP.r
    hBoundary (hp v) (hK v)
  obtain ⟨y, x, hSize, hHistory, _⟩ := solve MP cutoff U hsη (hκ ▸ κ.property) hρ hρe hBe heAct heMP huρ
    hCmMP hd hd₁ hBη hSmall S.s_le_one (fun v => A.scale_eq (w, v)) hFin
    (fun v => (hReal v).1) (fun v => (hReal v).2.1) ⟨hMassCont, hSlopeCont⟩ hFirst ht hAct hInit
    (fun v => (hReal v).2.2) hTwo hMap hLip hScalar hTrees hRead
  let f := 2 + 64 * Real.rpow εdeg.val (-(2 : ℝ)) * M
  have hf : 1 ≤ f := by
    dsimp [f]
    nlinarith only [mul_nonneg (Real.rpow_nonneg εdeg.property.1.le (-(2 : ℝ))) hM.le]
  have hdf : d ≤ f * d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hd.le
  have hdMember := hdf.trans hRate
  have hHalf : infraredScale (criticalHalfCutoff (cutoff y)).shell 0 = S.s.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ]
    simp [infraredScale, cutoff, A.scale_eq (w, y)]
  have hGeomSize := (A.matchedGeometry_le_of_support (w, y)).trans
    (mul_le_mul_of_nonneg_left hSize (by positivity [S.constants.scale_pos, S.s.property]))
  have hGeomRate := mul_le_mul_of_nonneg_right hGeom hd.le
  rw [mul_assoc] at hGeomRate
  have hGeometry := hGeomSize.trans
    (hGeomRate.trans (mul_le_mul_of_nonneg_left hdMember MP.C_pos.le))
  have hOrdered : conditionalRGInfraredEndpointNorm εdeg S.s κ (coefficientRgJetKernelOrdered (U y)) ≤
      conditionalRGInfraredEndpointNorm εdeg S.s κ (E y).kernel := by
    unfold conditionalRGInfraredEndpointNorm
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn : 2 ≤ n ∧ Even n
    · simp only [hn, coefficientRgJetKernelOrdered, (E y).toJetKernel_zeroJets n hn.1, le_refl, U]
    · simp only [hn, dite_false, le_refl]
  have hHalfScale : (criticalHalfCutoff (cutoff y)).shell.dStar.val = S.s.val / 2 := by
    change (cutoff y).shell.dStar.val / 2 = _
    rw [A.scale_eq (w, y)]
  have hy : ‖y.val.1‖ ≤ M * d :=
    ((norm_fst_le _).trans (physicalChartParameter_norm_le_chartNorm _)).trans hSize
  have hBudget := coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le
    εdeg S.s (criticalHalfCutoff (cutoff y)).shell.dStar κ hHalfScale (U y) y.val hd.le hM.le
    (hOrdered.trans (hSeed y)) hy
  have certify := A.member_of_selectedHistory MP rfl rfl (w, y) split L packing hc x (f * d)
    (hd.le.trans hdf) (hRate.trans hδMP) hr εdeg κ hε hκ hSupport hMargin (hp y) (hK y)
    hBudget hRate hδs hGeometry
  rw [hHalf] at certify
  obtain ⟨O, hO, hInit, hTie⟩ := certify (hHistory.mono_rates hd.le hdf hd.le hdMember)
  exact ⟨y, O, hO, hInit, hTie⟩

end TiltedIsing.Impl.Transfer
