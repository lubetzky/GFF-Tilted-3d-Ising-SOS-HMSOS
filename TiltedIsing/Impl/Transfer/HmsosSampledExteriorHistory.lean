-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBrouwer
import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.CoefficientSplitting

/-! # History transport for the every-output realization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The comparison needed to retain a given causal history when replacing its
compensated first-step representative. The initial matching uses the half-chart
readout. Each successor uses the untrimmed sampled output at the same prescribed
history. This comparison is at a single physical chart and history
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] def HmsosI103SampledExteriorHistoryComparisonAt
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) : Prop :=
  U.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
    V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) ∧
  ∀ j, sourceSampledCausalCriticalBeta D U H j = sourceSampledCausalCriticalBeta D V H j

/-- The comparison follows from equality of the initial physical symbols and
of the two untrimmed successor symbols near zero at the given history. The
radii may vary by shell. The subtractions and the normalization agree because
the same history supplies them on both sides. -/
theorem hmsosI103SampledExteriorHistoryComparisonAt_of_symbols
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) {r : ℝ} (hr : 0 < r) (hUV : U.SymbolEquivalent r V) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, ∃ rj > 0,
      (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) U (j + 1)).SymbolEquivalent rj
        (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) V (j + 1))) →
      HmsosI103SampledExteriorHistoryComparisonAt D U V H := by
  intro Dh R A g hShell
  refine ⟨hUV.localReadout_eq hr _, fun j => ?_⟩
  obtain ⟨rj, hrj, h⟩ := hShell j
  have hRead := h.localReadout_eq hrj (infraredScale Dh.shell (j + 1))
  unfold sourceSampledCausalCriticalBeta
  dsimp only
  rw [hRead]

/-- Exact equality of the scale-zero sampled trims is an alternative sufficient
condition for history transport, together with equality of the initial local
readouts. It makes each positive integration at the given history identical. -/
theorem hmsosI103SampledExteriorHistoryComparisonAt_of_trim_eq
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hRead : U.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
      V.localReadout (infraredScale (criticalHalfCutoff D).shell 0))
    (hTrim : @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0 =
      @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0) :
    HmsosI103SampledExteriorHistoryComparisonAt D U V H := by
  refine ⟨hRead, fun j => ?_⟩
  simp only [sourceSampledCausalCriticalBeta,
    coefficientRgSampledIntegratedKernel_succ_eq_of_trim_eq D _ _ U V hTrim j]

/-- Equal adapted action classes give the initial matching and successor
readouts used by the history comparison, including the half-chart units. -/
theorem hmsosI103SampledExteriorHistoryComparisonAt_of_action_eq
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p) (H : SourceCriticalHistory) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, coefficientRgSampledIntegratedAction D g (criticalOuterHistory A) U j =
      coefficientRgSampledIntegratedAction D g (criticalOuterHistory A) V j) →
      HmsosI103SampledExteriorHistoryComparisonAt D U V H := by
  intro Dh R A g hAction
  have hRead (j : ℕ) :
      (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) U j).localReadout
        (infraredScale Dh.shell j) =
      (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) V j).localReadout
        (infraredScale Dh.shell j) :=
    sourceRGAction_localReadout_congr D j (Quotient.exact (hAction j)) _
  refine ⟨hRead 0, fun j => ?_⟩
  unfold sourceSampledCausalCriticalBeta
  dsimp only
  rw [hRead (j + 1)]

private theorem sourceCriticalForwardStep_congr_at
    {B B' : SourceCriticalHistory → ℕ → JetLocalCoefficients}
    {H : SourceCriticalHistory} (h : SourceCriticalForwardStep B H)
    (he : ∀ j, B H j = B' H j) : SourceCriticalForwardStep B' H := by
  intro j
  have hj := h j
  rwa [he j] at hj

set_option backward.isDefEq.respectTransparency false in
/-- Once the initial matching and sampled forcing agree, the same history
satisfies the realized-member predicate on the replacement interaction.
All the decay and normalization estimates already depend on that history. -/
theorem LastModeSampledTunedHistoryAt.rebase_of_exteriorHistoryComparison
    {D : AdaptedInfraredCutoffData} {U V : JetKernel D.shell.p}
    {H : SourceCriticalHistory} {MP : CoefficientRgMatchedFlowParameters} {β : ℝ}
    (hU : LastModeSampledTunedHistoryAt D U H MP β)
    (hCompare : HmsosI103SampledExteriorHistoryComparisonAt D U V H) :
    LastModeSampledTunedHistoryAt D V H MP β := by
  obtain ⟨hStep, hInit, hRest⟩ := hU
  refine ⟨?_, hCompare.1.symm.trans hInit, hRest⟩
  dsimp only
  intro j
  have hForward : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D U) H := by
    intro k
    simpa only [sourceSampledCausalCriticalBeta, coefficientRgSampledIntegratedKernel] using hStep k
  have hNew := sourceCriticalForwardStep_congr_at hForward hCompare.2
  simpa only [sourceSampledCausalCriticalBeta, coefficientRgSampledIntegratedKernel] using hNew j

end TiltedIsing.Impl.Transfer
