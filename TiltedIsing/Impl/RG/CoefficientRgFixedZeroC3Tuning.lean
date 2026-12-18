-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Brouwer
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TwoHistory
import TiltedIsing.Impl.RG.CoefficientRgSampledForcingFinitePrefix

/-! # The full-scale C3 solve with analytic bounds supplied by the chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51 TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal

/-- Full-scale C3 matching from first-step endpoint budgets and joint
forcing continuity. The chart supplies the two-history inequalities
with constants chosen before the endpoint and the activity. -/
theorem physicalPacketFive_c3Match_of_trialBudgets_and_continuity
    (E : InfraredShellData) (F : TemperatureIndexedFamily (ℝ × ℝ))
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hPrinted : GMT17Proposition10Input) (hBrouwer : BrouwerFixedPointInput)
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S B₀ a B η δ₀ M : ℝ, 0 < S ∧ 0 < B₀ ∧ 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < δ₀ ∧ 0 < M ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a * (B * d)) ≤ B * d) ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b),
        s.val ≤ S → b ≤ B₀ →
        ∀ (w : DressedSourceParameter s.val b → W.weights),
          let D (y : DressedSourceParameter s.val b) := P.O (w y) y
          ∀ (U : ∀ y, JetKernel (D y).shell.p) (d : ℝ),
          0 < d → B * d ≤ η → d ≤ δ₀ → M * d < b * s.val →
          (∀ y, (U y).FiniteAt κ ρ s.val) →
          (∀ y, (U y).PhysicalReal) →
          (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s.val / 2))) →
          ((Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
            (Continuous fun y => ((U y).localReadout s.val |>.slope 0 0,
              (U y).localReadout s.val |>.slope 0 1))) →
          (∀ y, s.val⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
            ‖((U y).localReadout s.val |>.slope 0 0, (U y).localReadout s.val |>.slope 0 1)‖ ≤ d) →
          (∀ y, (@JetKernel.trim (jetF54SamplingKernel (D y)) _ (U y) (D y).shell 0).normAt
            κ ρ (infraredScale (D y).shell 0) ≤ ENNReal.ofReal d) →
          let t := fun y => ((U y).localReadout (s.val / 2)).quartic.re
          let e := B * d
          let r := a * e
          (∀ y, |t y| ≤ d) →
          (∀ j, Continuous (fun p : DressedSourceParameter s.val b × CoefficientRgHistoryCoordinateBall r =>
            sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
              (D p.1) (U p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
                (coefficientRgHistoryOfCoordinateBall p.2)) j)))) →
          ∃ (y : DressedSourceParameter s.val b) (x : SourceCriticalCoordinates),
            physicalChartParameterNorm y.val ≤ M * d ∧ ‖x‖ ≤ r ∧
            let H := sourceCriticalHistoryOfCoordinates (t y) x
            let V := coefficientRgCompensatedInitialInteraction (U y) s.val y.val
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
            SourceCriticalHistoryReal H ∧ SourceCriticalHistorySmall H e r ∧
            SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) V) H ∧
            V.localReadout (s.val / 2) =
              (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 := by
  obtain ⟨S, B₀, e₀, δ₀, C, hS, hB₀, he₀, hδ₀, hC, κ, ρ, hκ, hκmax, hρ, hTwo⟩ :=
    physicalPacketFive_c3TwoHistory_of_externalInputs E F W hexistence hparity hPrinted support hsupport κmax
  obtain ⟨a, B, η, M, ha, hB, hη, hM, budget, hSolve⟩ :=
    physicalPacketFive_c3Match_of_twoHistory_and_finiteReadouts hBrouwer hC
  refine ⟨min S (2 * η), B₀, a, B, min η e₀, δ₀, M,
    lt_min hS (mul_pos (by norm_num) hη), hB₀, ha, hB, lt_min hη he₀, hδ₀, hM,
    (fun d hd he => budget d hd (he.trans (min_le_left _ _))),
    κ, ρ, hκ, hκmax, hρ, ?_⟩
  intro s b P hs hb w D U d hd he hδ hmargin hFinite hReal hFirstReal hRead hSize hTrim t e r ht hCont
  have hsη : s.val / 2 ≤ η := (div_le_iff₀ (by norm_num)).2
    (by simpa only [mul_comm] using hs.trans (min_le_right _ _))
  have hePos : 0 < e := mul_pos hB hd
  have hr : 0 ≤ r := (mul_pos ha hePos).le
  have hScale (y : DressedSourceParameter s.val b) :
      infraredScale (criticalHalfCutoff (D y)).shell 0 = s.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ, infraredScale, pow_zero, div_one, (P.chart (w y) y).1]
  apply hSolve P w U hsη hκ (zero_lt_one.trans_le hρ) hd (he.trans (min_le_left _ _))
    hmargin hFinite hReal hFirstReal hRead hSize ht
  · intro y
    have h := hTwo s b P (hs.trans (min_le_left _ _)) hb (w y) y (U y) e r d
      hePos (he.trans (min_le_right _ _)) hr hd.le hδ (hTrim y)
    change CoefficientRgSampledTwoHistoryBounds _ (infraredScale (criticalHalfCutoff (D y)).shell 0)
      e r d C at h
    simpa only [hScale] using h
  · exact fun j => coefficientRgSampledForcing_finiteReadout_of_continuous hr D U t j (hCont j)

end TiltedIsing.Impl.RG.Packet3
