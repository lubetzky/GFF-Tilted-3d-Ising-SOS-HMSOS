-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalFixedPoint
import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensationReality
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import Mathlib.Tactic

/-! # Matching the initial quadratic jet on the sampled recursion -/

public section

namespace TiltedIsing.Impl.RG

/-- At prescribed history, every positive integration index starts from
the trimmed initial endpoint. The zeroth action remains the untrimmed
input. -/
theorem coefficientRgSampledIntegratedKernel_succ_eq_of_trim_eq
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (U V : JetKernel D.shell.p)
    (hTrim : @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0 =
      @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) (j : ℕ) :
    coefficientRgSampledIntegratedKernel D g H U (j + 1) =
      coefficientRgSampledIntegratedKernel D g H V (j + 1) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D g
  have hFlow (k : ℕ) : G.irrelevantFlow D.shell H U k = G.irrelevantFlow D.shell H V k := by
    induction k with
    | zero => exact hTrim
    | succ k ih => simp only [JetKernelIntegration.irrelevantFlow, ih]
  change G.flowOutput D.shell H U j = G.flowOutput D.shell H V j
  simp only [JetKernelIntegration.flowOutput, JetKernelIntegration.flowInput, hFlow j]

/-- The localized quadratic compensation has zero trim, so it leaves
the generated causal beta unchanged at a common prescribed history.
The full initial readout still uses the compensated kernel (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sourceSampledCausalCriticalBeta_compensated_eq
    (D : AdaptedInfraredCutoffData) (U : JetKernel D.shell.p) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hU : U.FiniteAt κ ρ (infraredScale D.shell 0))
    (y : PhysicalChartParameter) (H : SourceCriticalHistory) (j : ℕ) :
    sourceSampledCausalCriticalBeta D
      (coefficientRgCompensatedInitialInteraction U (infraredScale D.shell 0) y) H j =
      sourceSampledCausalCriticalBeta D U H j := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell 0
  let Q := JetKernel.localize D.shell.p s (coefficientRgCompensatingJet y)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hQ : Q.FiniteAt κ ρ s := JetKernel.localize_finiteAt D.shell.p κ ρ s _
  have hTrim : (coefficientRgCompensatedInitialInteraction U s y).trim D.shell 0 =
      U.trim D.shell 0 := by
    change (U.add Q).trim D.shell 0 = _
    rw [JetKernel.trim_add_of_finiteAt hU hQ hκ hρ hs D.shell 0
      (jetF54SamplingKernel_valid D 0), JetKernel.trim_localize]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  have hStep (g : SourceRGNormalizedShells) (A : JetKernelPrescribedHistory) :
      coefficientRgSampledIntegratedKernel D g A
        (coefficientRgCompensatedInitialInteraction U (infraredScale D.shell 0) y) (j + 1) =
        coefficientRgSampledIntegratedKernel D g A U (j + 1) :=
    coefficientRgSampledIntegratedKernel_succ_eq_of_trim_eq D g A _ U hTrim j
  simp only [sourceSampledCausalCriticalBeta, hStep]

/-- The sampled matching map uses the signed first-step readouts and
the tuned coordinates from the sampled causal recursion. -/
structure CoefficientRgSampledPhysicalMatchingInputs
    {s b : ℝ} (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
    (U : ∀ y : DressedSourceParameter s b, JetKernel (D y).shell.p)
    (x : DressedSourceParameter s b → SourceCriticalCoordinates)
    (κ ρ C d : ℝ) : Prop where
  scale : ∀ y, (D y).shell.dStar.val = s
  finiteAt : ∀ y, (U y).FiniteAt κ ρ s
  firstReal : ∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s / 2))
  firstContinuous : (Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
    (Continuous fun y => ((U y).localReadout s |>.slope 0 0,
      (U y).localReadout s |>.slope 0 1))
  firstSmall : ∀ y, s⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
    ‖((U y).localReadout s |>.slope 0 0, (U y).localReadout s |>.slope 0 1)‖ ≤ d
  tuned : ∀ y,
    let H := sourceCriticalHistoryOfCoordinates ((U y).localReadout (s / 2)).quartic.re (x y)
    SourceCriticalHistoryReal H ∧
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) (U y)) H
  tunedContinuous : Continuous fun y => criticalHistoryQuadratic (x y) 0
  tunedSmall : ∀ y, ‖criticalHistoryQuadratic (x y) 0‖ ≤ C * d

/-- At the Brouwer point, the same tuned history is causal for the
compensated physical interaction and has its exact initial readout.
The normalization is the canonical sampled scalar recursion (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgSampledPhysicalMatch_of_matchingInputs
    (hB : BrouwerFixedPointInput) {s b d M C κ ρ : ℝ}
    {D : DressedSourceParameter s b → AdaptedInfraredCutoffData}
    {U : ∀ y : DressedSourceParameter s b, JetKernel (D y).shell.p}
    {x : DressedSourceParameter s b → SourceCriticalCoordinates}
    (h : CoefficientRgSampledPhysicalMatchingInputs D U x κ ρ C d)
    (hs : 0 < s) (hκ : 0 < κ) (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hM : 3 * (C + 1) < M) (hMpos : 0 ≤ M) (hmargin : M * d < b * s) :
    ∃ y : DressedSourceParameter s b, physicalChartParameterNorm y.val ≤ M * d ∧
      let H := sourceCriticalHistoryOfCoordinates ((U y).localReadout (s / 2)).quartic.re (x y)
      let V := coefficientRgCompensatedInitialInteraction (U y) s y.val
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
      SourceCriticalHistoryReal H ∧
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y) V) H ∧
      V.localReadout (s / 2) =
        (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 := by
  let q := fun y => coefficientRgOuterTunedPlusJet (criticalHistoryQuadratic (x y) 0)
  let σ := fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0
  let g := fun y => ((U y).localReadout s |>.slope 0 0, (U y).localReadout s |>.slope 0 1)
  obtain ⟨y, hy, hm⟩ := coefficientRgMatchedOuterJet_of_chartBounds hB hs hd hM hMpos hmargin
    q σ g (coefficientRgOuterTunedPlusJet_continuous.comp h.tunedContinuous)
    h.firstContinuous.1 h.firstContinuous.2
    (fun y => (coefficientRgOuterTunedPlusJet_norm_le _).trans (h.tunedSmall y)) h.firstSmall
  have hOuter : infraredScale (D y).shell 0 = s := by
    simpa [infraredScale] using h.scale y
  have hU : (U y).FiniteAt κ ρ (infraredScale (D y).shell 0) := hOuter ▸ h.finiteAt y
  obtain ⟨hReal, hForward⟩ := h.tuned y
  let H := sourceCriticalHistoryOfCoordinates ((U y).localReadout (s / 2)).quartic.re (x y)
  refine ⟨y, hy, hReal, ?_, ?_⟩
  · have hBeta : sourceSampledCausalCriticalBeta (D y)
        (coefficientRgCompensatedInitialInteraction (U y) (infraredScale (D y).shell 0) y.val) =
        sourceSampledCausalCriticalBeta (D y) (U y) :=
      funext fun H' => funext
        (sourceSampledCausalCriticalBeta_compensated_eq (D y) (U y) hκ hρ hU y.val H')
    rw [hOuter] at hBeta
    change SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (D y)
      (coefficientRgCompensatedInitialInteraction (U y) s y.val)) H
    rw [hBeta]
    exact hForward
  · let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
    exact coefficientRgCompensatedInitialInteraction_readout_of_outerMatch
      (h.finiteAt y) hκ hρ hs y.val (x y) (fun j => 1 + (R.z (j + 1) : ℂ))
      (coefficientRgCompensatedInitialInteraction_readout_real_of_real
        (h.finiteAt y) hκ hρ hs y.val (s / 2) (h.firstReal y)) hReal hm

end TiltedIsing.Impl.RG
