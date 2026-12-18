-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler

/-! # Shared readouts for ordinary sampled matching -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- Extend the weighted history coordinates after shell `j` by zero. -/
@[expose] noncomputable def hmsosSampledExtendReadoutHistory {j : ℕ}
    (u : Fin (j + 1) → CoefficientRgHistoryEntry) : SourceCriticalCoordinates :=
  coefficientRgHistoryOfCoordinateBall (r := ‖u‖)
    ⟨fun k => if hk : k < j + 1 then u ⟨k, hk⟩ else 0, by
      intro k _
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only
      split
      · exact norm_le_pi_norm u _
      · rw [norm_zero]
        exact norm_nonneg _⟩

/-- A common activity radius for the mass, slope, quartic and finite
sampled forcing readouts. At a fixed weight, continuity is in the
physical parameter and in the finite weighted history coordinates
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The seed in every readout
is the same one with the supplied full norm and initial trim. -/
@[expose] def HmsosSampledFixedWeightReadouts
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (C : JetFlowConstants) : Prop :=
  ∃ rRead : ℝ, 0 < rRead ∧ ∀ w : W,
    let Y := DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar
    ∀ (U : ∀ y : Y, JetKernel (D w y).shell.p) {ε δ r B : ℝ},
      0 ≤ δ → δ ≤ ε → ε ≤ C.ε₀ → ε ≤ rRead → 0 ≤ r → r ≤ ε →
      (∀ n l z, Continuous fun y => (U y).value n l z) →
      (∀ y, (U y).normAt C.κ C.ρ S.s.val ≤ ENNReal.ofReal B) →
      (∀ y, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U y) (D w y).shell 0).normAt
        C.κ C.ρ (infraredScale (D w y).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
      let t y := ((U y).localReadout (S.s.val / 2)).quartic.re
      (∀ y, |t y| + criticalFlowHistoryDecayConstant * r ≤ ε) →
      (∀ y H, SourceCriticalHistorySmall H ε r →
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D w y) H.lambda)
        let g := criticalCausalShells (criticalHalfCutoff (D w y))
          (criticalMatchingShell (criticalHalfCutoff (D w y)) (adaptedInfraredCutoff (D w y) 0) false)
          R.z R.Z false
        (∀ k, ‖1 + (R.z (k + 1) : ℂ) - 1‖ ≤ ε) ∧
        (∀ k, SourceRGShellBounds (D w y) k C.κ C.c₁ C.cΓ (g k))) →
      (Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
      (Continuous fun y => ((U y).localReadout S.s.val |>.slope 0 0,
        (U y).localReadout S.s.val |>.slope 0 1)) ∧ Continuous t ∧
      ∀ j : ℕ,
        let restrict : Y × CoefficientRgHistoryCoordinateBall r →
            Y × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
          fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
          (sourceSampledCausalCriticalBeta (D w p.1) (U p.1)
            (sourceCriticalHistoryOfCoordinates (t p.1) (hmsosSampledExtendReadoutHistory p.2)) j)))
          (Set.range restrict)

end TiltedIsing.Impl.Transfer
