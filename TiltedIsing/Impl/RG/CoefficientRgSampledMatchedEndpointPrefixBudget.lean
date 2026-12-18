-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedHistory
import Mathlib.Tactic

/-! # Matching on the signed endpoint at its temperature rate -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A uniform sampled two-history estimate and finite-shell readout
continuity on the signed initial endpoint give the compensated Brouwer
point with a history of order `d` and the quantitative budget for its continuous prefix. The ball constants are chosen from
the two-history constant before the chart and its activity amplitude
(the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; §5.4.3 [`sec:physical-matching`]). -/
theorem coefficientRgSampledEndpointMatch_withPrefixBudget_of_twoHistory_and_finiteReadouts
    (hBrouwer : BrouwerFixedPointInput) {C : ℝ} (hC : 0 < C) :
    ∃ a B η M : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧
      (∀ d : ℝ, 0 < d → B * d ≤ η →
        d ≤ B * d ∧ a * (B * d) ≤ B * d ∧
        d + criticalFlowHistoryDecayConstant * (a * (B * d)) ≤ B * d) ∧
      ∀ {s b κ ρ d : ℝ} (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
        (U : ∀ y, JetKernel (D y).shell.p),
      0 < s → s / 2 ≤ η → 0 < κ → 0 < ρ → 0 < d → B * d ≤ η → M * d < b * s →
      (∀ y, (D y).shell.dStar.val = s) → (∀ y, (U y).FiniteAt κ ρ s) →
      (∀ y, (U y).PhysicalReal) →
      (∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s / 2))) →
      ((Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
        (Continuous fun y => ((U y).localReadout s |>.slope 0 0,
          (U y).localReadout s |>.slope 0 1))) →
      (∀ y, s⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
        ‖((U y).localReadout s |>.slope 0 0, (U y).localReadout s |>.slope 0 1)‖ ≤ d) →
      let t := fun y => ((U y).localReadout (s / 2)).quartic.re
      let e := B * d
      let r := a * e
      let beta := fun y H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D y) (U y) H j)
      (∀ y, |t y| ≤ d) →
      (∀ y H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H e r →
        (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖beta y H j‖)) ≤
          ENNReal.ofReal (C * (d + e * (r + s / 2) + e ^ 2))) →
      (∀ y H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
        SourceCriticalHistorySmall H e r → SourceCriticalHistorySmall H' e r →
        H.lambda 0 = H'.lambda 0 →
        (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖beta y H j - beta y H' j‖)) ≤
          ENNReal.ofReal (C * (e + s / 2 + d / e)) * sourceCriticalHistoryDistance H H') →
      (∀ j,
        let restrict : DressedSourceParameter s b × CoefficientRgHistoryCoordinateBall r →
            DressedSourceParameter s b × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
          fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (beta p.1
          (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j))
          (Set.range restrict)) →
      ∃ (y : DressedSourceParameter s b) (x : SourceCriticalCoordinates),
        physicalChartParameterNorm y.val ≤ M * d ∧ ‖x‖ ≤ r ∧
        let H := sourceCriticalHistoryOfCoordinates (t y) x
        let V := coefficientRgCompensatedInitialInteraction (U y) s y.val
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
        SourceCriticalHistoryReal H ∧ SourceCriticalHistorySmall H e r ∧
        SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) V) H ∧
        V.localReadout (s / 2) =
          (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 := by
  obtain ⟨a, η, ha, _, hη, prepare⟩ := coefficientRgHistoryRadius_of_endpointRate hC
  obtain ⟨B, hB, hB₁, budget⟩ := prepare 1 1 zero_le_one zero_le_one
  let M := 3 * (a * B + 1) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨a, B, η, M, ha, hB, hη, hM, ?_, ?_⟩
  · intro d hd hBd
    obtain ⟨_, _, hRadius, hInitial, _⟩ := budget d 0 d hd hBd le_rfl hη.le (by
      rw [abs_of_pos hd, one_mul])
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB₁ hd.le, hRadius,
      by simpa only [abs_of_pos hd] using hInitial⟩
  intro s b κ ρ d D U hs hsη hκ hρ hd hdη hmargin hScale hFinite hReal hFirstReal hFirstContinuous
    hFirstSmall t e r beta ht hSize hDiff hReadouts
  have hNumerics (y : DressedSourceParameter s b) :=
    budget d (s / 2) (t y) hd hdη (by positivity) hsη (by simpa only [one_mul] using ht y)
  let y₀ : DressedSourceParameter s b := ⟨0, by
    have hbs : 0 ≤ b * s := (mul_pos hM hd).le.trans hmargin.le
    simpa [physicalChartParameterNorm] using hbs⟩
  obtain ⟨he, hr, hre, _, hMap, hContract⟩ := hNumerics y₀
  simp only [one_mul] at hMap hContract
  have hCont (j : ℕ) := coefficientRgSampledForcing_continuous_of_finiteReadout D U t j (hReadouts j)
  have hNonnegSize : 0 ≤ C * (d + e * (r + s / 2) + e ^ 2) := by positivity
  have hNonnegDiff : 0 ≤ C * (e + s / 2 + d / e) := by positivity
  obtain ⟨x, hx, hNorm⟩ := coefficientRgSampledTunedChart_of_twoHistory_and_betaContinuity D U
    hr hre hNonnegSize hNonnegDiff hd hMap hContract hScale hFinite hReal hFirstReal hFirstContinuous
    hFirstSmall (fun y => (hNumerics y).2.2.2.1) hSize hDiff hCont
  have hRate : r / d = a * B := by
    change a * (B * d) / d = a * B
    rw [← mul_assoc, mul_div_cancel_right₀ _ hd.ne']
  rw [hRate] at hx
  obtain ⟨y, hy, hrY, hf, hRead⟩ := coefficientRgSampledPhysicalMatch_of_matchingInputs
    hBrouwer hx hs hκ hρ hd.le (by dsimp [M]; linarith) hM.le hmargin
  exact ⟨y, x y, hy, (hNorm y).1, hrY,
    sourceCriticalHistorySmall_of_coordinates hr hre (hNumerics y).2.2.2.1 (x y) (hNorm y).1,
    hf, hRead⟩

end TiltedIsing.Impl.RG
