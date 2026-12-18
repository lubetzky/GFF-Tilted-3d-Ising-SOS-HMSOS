-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightReadouts
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory

/-! # Readout continuity on the common parameter ball -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The finite readouts of a single fibre, in the parameter coordinates
and history extension used by the sampled Brouwer solver. -/
@[expose] def HmsosI103SampledFibreReadoutsAt {Y : Type} [TopologicalSpace Y]
    (D : Y → AdaptedInfraredCutoffData) (C : JetFlowConstants) (s rRead : ℝ) : Prop :=
    ∀ (U : ∀ y : Y, JetKernel (D y).shell.p) {ε δ r B : ℝ},
      0 ≤ δ → δ ≤ ε → ε ≤ C.ε₀ → ε ≤ rRead → 0 ≤ r → r ≤ ε →
      (∀ n l z, Continuous fun y => (U y).value n l z) →
      (∀ y, (U y).normAt C.κ C.ρ s ≤ ENNReal.ofReal B) →
      (∀ y, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U y) (D y).shell 0).normAt
        C.κ C.ρ (infraredScale (D y).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
      let t y := ((U y).localReadout (s / 2)).quartic.re
      (∀ y, |t y| + criticalFlowHistoryDecayConstant * r ≤ ε) →
      (∀ y H, SourceCriticalHistorySmall H ε r →
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
        let g := criticalCausalShells (criticalHalfCutoff (D y))
          (criticalMatchingShell (criticalHalfCutoff (D y)) (adaptedInfraredCutoff (D y) 0) false)
          R.z R.Z false
        (∀ k, ‖1 + (R.z (k + 1) : ℂ) - 1‖ ≤ ε) ∧
        (∀ k, SourceRGShellBounds (D y) k C.κ C.c₁ C.cΓ (g k))) →
      (Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
      (Continuous fun y => ((U y).localReadout s |>.slope 0 0,
        (U y).localReadout s |>.slope 0 1)) ∧ Continuous t ∧
      ∀ j : ℕ,
        let restrict : Y × CoefficientRgHistoryCoordinateBall r →
            Y × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
          fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
          (sourceSampledCausalCriticalBeta (D p.1) (U p.1)
            (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
          (Set.range restrict)


private theorem hmsosSampledExtendReadoutHistory_eq {j : ℕ}
    (u : Fin (j + 1) → CoefficientRgHistoryEntry) :
    hmsosSampledExtendReadoutHistory u = coefficientRgExtendHistoryEntries u := rfl

private theorem fibreReadouts_reindex
    {s s' b b' : ℝ} (hs : s = s') (hb : b = b')
    (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
    (C : JetFlowConstants) (scale rRead : ℝ) :
    HmsosI103SampledFibreReadoutsAt D C scale rRead →
    HmsosI103SampledFibreReadoutsAt
      (fun y : DressedSourceParameter s' b' => D ⟨y.val, by simpa only [hs, hb] using y.property⟩)
      C scale rRead := by
  subst s' b'
  exact id

/-- Transport the common radius to the reindexed physical fibres. The
reindexing preserves the cutoff, seed, and finite history formulas. -/
theorem hmsosI103SampledFixedWeightReadouts_reindex
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
    (C : JetFlowConstants) (h : HmsosSampledFixedWeightReadouts S D C) :
    ∃ rRead > (0 : ℝ), ∀ w : W,
      HmsosI103SampledFibreReadoutsAt
        (fun y => (HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hD).cutoff (w, y))
        C S.s.val rRead := by
  obtain ⟨rRead, hr, hRead⟩ := h
  refine ⟨rRead, hr, fun w => ?_⟩
  apply fibreReadouts_reindex (congrArg Subtype.val (S.s_eq w)) (S.b_eq w) (D w)
  simpa only [HmsosI103SampledFibreReadoutsAt, ← hmsosSampledExtendReadoutHistory_eq] using hRead w

/-- The fixed-weight readout premise at an arbitrary selected first
step and its physical fibres. The calculus is the one used by the signed
seed and causal tree bounds. -/
@[expose] def HmsosI103SampledFixedWeightReadoutInput : Prop :=
  ∀ {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hChart : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
    (hScaleπ : S.constants.scale < Real.pi)
    (C CR : JetFlowConstants)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hCR : @JetFlowCalculusBounds coefficientRgReferenceSampler CR)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hKinetic : ∀ w y, m ≤ ‖linearDispersion (D w y).shell 0 (jetMomentumBasis 0)‖)
    (hDet : ∀ w y, d ≤ |LinearMap.det (D w y).A.toLinearEquiv.toLinearMap|)
    (hRef : ∀ w y (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D w y) k CR.κ CR.c₁ CR.cΓ (criticalComplexShells (D w y) z true k))
    {G : ℝ} (hG : 0 ≤ G) (hCap : G * S.s.val ≤ 1 / 8)
    (hTaylor : ∀ w y k ν q, q ∈ adaptedInfraredMomentumAnnulus (D w y) k →
      ‖localDispersion (D w y).shell ν q - linearDispersion (D w y).shell ν q‖ ≤
        G * infraredScale (D w y).shell k ^ 2),
    HmsosSampledFixedWeightReadouts S D C

end TiltedIsing.Impl.Transfer
