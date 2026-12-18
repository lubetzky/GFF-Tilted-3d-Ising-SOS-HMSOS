-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedEndpointPrefixBudget
public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryPremise

/-! # Prescribed-zero Brouwer matching on the C3 outer chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Apply the sampled endpoint solve at the full-scale C3 member.
The first-step readouts come from the same trial endpoint `U`.
The two-history inequalities and finite-prefix forcing continuity remain
explicit analytic inputs. The matching radius is chosen before the member and
the activity bound, and the resulting history uses the compensated kernel. -/
theorem physicalPacketFive_c3Match_of_twoHistory_and_finiteReadouts
    (hBrouwer : BrouwerFixedPointInput) {C : ℝ} (hC : 0 < C) :
    ∃ a B η M : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a * (B * d)) ≤ B * d) ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
        {s : {x : ℝ // 0 < x}} {b κ ρ d : ℝ}
        (P : C3FirstStepMember W support s b)
        (w : DressedSourceParameter s.val b → W.weights),
      let D (y : DressedSourceParameter s.val b) := P.O (w y) y
      ∀ (U : ∀ y, JetKernel (D y).shell.p),
      s.val / 2 ≤ η → 0 < κ → 0 < ρ → 0 < d → B * d ≤ η → M * d < b * s.val →
      (∀ y, (U y).FiniteAt κ ρ s.val) →
      (∀ y, (U y).PhysicalReal) →
      (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s.val / 2))) →
      ((Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
        (Continuous fun y => ((U y).localReadout s.val |>.slope 0 0,
          (U y).localReadout s.val |>.slope 0 1))) →
      (∀ y, s.val⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
        ‖((U y).localReadout s.val |>.slope 0 0, (U y).localReadout s.val |>.slope 0 1)‖ ≤ d) →
      let t := fun y => ((U y).localReadout (s.val / 2)).quartic.re
      let e := B * d
      let r := a * e
      let beta := fun y H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D y) (U y) H j)
      (∀ y, |t y| ≤ d) →
      (∀ y, CoefficientRgSampledTwoHistoryBounds (beta y) (s.val / 2) e r d C) →
      (∀ j,
        let restrict : DressedSourceParameter s.val b × CoefficientRgHistoryCoordinateBall r →
            DressedSourceParameter s.val b × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
          fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (beta p.1
          (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j))
          (Set.range restrict)) →
      ∃ (y : DressedSourceParameter s.val b) (x : SourceCriticalCoordinates),
        physicalChartParameterNorm y.val ≤ M * d ∧ ‖x‖ ≤ r ∧
        let H := sourceCriticalHistoryOfCoordinates (t y) x
        let V := coefficientRgCompensatedInitialInteraction (U y) s.val y.val
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
        SourceCriticalHistoryReal H ∧ SourceCriticalHistorySmall H e r ∧
        SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) V) H ∧
        V.localReadout (s.val / 2) =
          (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 := by
  obtain ⟨a, B, η, M, ha, hB, hη, hM, budget, solve⟩ :=
    coefficientRgSampledEndpointMatch_withPrefixBudget_of_twoHistory_and_finiteReadouts hBrouwer hC
  refine ⟨a, B, η, M, ha, hB, hη, hM, budget, ?_⟩
  intro W support s b κ ρ d P w D U hsη hκ hρ hd hdη hmargin hFinite hReal hFirstReal
    hFirstCont hFirstSmall t e r beta ht hTwo hPrefix
  exact solve D U s.property hsη hκ hρ hd hdη hmargin
    (fun y => congrArg Subtype.val (P.chart (w y) y).1) hFinite hReal hFirstReal
    hFirstCont hFirstSmall ht (fun y => (hTwo y).1) (fun y => (hTwo y).2) hPrefix

end TiltedIsing.Impl.RG.Packet3
