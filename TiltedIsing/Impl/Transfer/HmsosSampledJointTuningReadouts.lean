-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningPrefix
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity

/-! # Joint finite readouts of the selected signed first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Set
open scoped ENNReal

/-- The mass, slope, quartic and every finite sampled forcing readout are
jointly continuous for the same input on the selected chart. The signed
first-step estimates supply the seed norm and its trim. The activity
radius precedes the seed, chart point and prefix (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.jointReadouts_of_seedNorm_and_shellBounds
    {Q : Set OpenDensitySimplex} (hQ : IsCompact Q) (q₀ : Q)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (hScaleπ : S.constants.scale < Real.pi)
    (C CR : JetFlowConstants)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hCR : @JetFlowCalculusBounds coefficientRgReferenceSampler CR)
    (hRef : ∀ v (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (A.cutoff v) k CR.κ CR.c₁ CR.cΓ (criticalComplexShells (A.cutoff v) z true k))
    {G : ℝ} (hG : 0 ≤ G) (hCap : G * S.s.val ≤ 1 / 8)
    (hTaylor : ∀ v k w q, q ∈ adaptedInfraredMomentumAnnulus (A.cutoff v) k →
      ‖localDispersion (A.cutoff v).shell w q - linearDispersion (A.cutoff v).shell w q‖ ≤
        G * infraredScale (A.cutoff v).shell k ^ 2) :
    let Y := DressedSourceParameter S.s.val S.b.val
    let X := Q × Y
    ∃ a : ℝ, 0 < a ∧ ∀ (U : ∀ v : X, JetKernel (A.cutoff v).shell.p)
      {ε δ r B : ℝ}, 0 ≤ δ → δ ≤ ε → ε ≤ C.ε₀ → ε ≤ a → 0 ≤ r → r ≤ ε →
      (∀ n l z, Continuous fun v => (U v).value n l z) →
      (∀ v, (U v).normAt C.κ C.ρ S.s.val ≤ ENNReal.ofReal B) →
      (∀ v, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U v) (A.cutoff v).shell 0).normAt
        C.κ C.ρ (infraredScale (A.cutoff v).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
      let t v := ((U v).localReadout (S.s.val / 2)).quartic.re
      (∀ v, |t v| + criticalFlowHistoryDecayConstant * r ≤ ε) →
      (∀ v H, SourceCriticalHistorySmall H ε r →
        let D := A.cutoff v
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
        let g := criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
        (∀ k, ‖1 + (R.z (k + 1) : ℂ) - 1‖ ≤ ε) ∧
        (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (g k))) →
      (Continuous fun v => (U v).symbol 1 (jetQuadraticLabels 0) 0) ∧
      (Continuous fun v => ((U v).localReadout S.s.val |>.slope 0 0,
        (U v).localReadout S.s.val |>.slope 0 1)) ∧ Continuous t ∧
      ∀ (j : ℕ),
        let restrict : X × CoefficientRgHistoryCoordinateBall r →
            X × (Fin (j + 1) → CoefficientRgHistoryEntry) := fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
          (sourceSampledCausalCriticalBeta (A.cutoff p.1) (U p.1)
            (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
          (range restrict) := by
  intro Y X
  obtain ⟨a, ha, hPrefix⟩ := A.finiteReadout_continuous_of_signedSeed_and_shellBounds hQ q₀
    hMargin hSmall hScaleπ C CR hC hCR hRef hG hCap hTaylor
  refine ⟨a, ha, ?_⟩
  intro U ε δ r B hδ hδε hε hεa hr hre hCoeff hNorm hTrim t ht hCtrl
  obtain ⟨hMass, hSlope, hQuartic⟩ := coefficientRgSampledInitialReadout_continuous_of_normBound
    (fun v => (A.cutoff v).shell.p) U C.κ_pos (zero_lt_one.trans_le C.rho_ge_one)
    S.s.property hNorm hCoeff
  refine ⟨hMass, hSlope, hQuartic, ?_⟩
  intro j
  exact hPrefix U hδ hδε hε hεa hr hre hCoeff hNorm hTrim ht hCtrl j

end TiltedIsing.Impl.Transfer
