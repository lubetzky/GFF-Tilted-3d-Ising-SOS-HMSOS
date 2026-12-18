-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledTuningEndpointBounds
public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryPremise
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart

/-! # The compact two-history estimate in the selected frame's weights -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The simultaneous bound on the residual and on the full causal forcing
of the selected chart. The common activity radius and forcing constant
are fixed before the moving weight, chart point and endpoint (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
@[expose] def HmsosI103SampledPhysicalTwoHistoryAt
    {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S) (K : JetFlowConstants)
    (εdeg : ConditionalRGDegreeParameter) (r C : ℝ) : Prop :=
  ∀ (v : I × DressedSourceParameter S.s.val S.b.val)
    (E : RenormalizedQuasiparticleInteraction) (hp : E.fermiPoint = (A.cutoff v).shell.p)
    (δ : ℝ), 0 ≤ δ → δ ≤ K.ε₀ →
    conditionalRGInfraredEndpointNorm εdeg S.s ⟨K.κ, K.κ_pos⟩ E.kernel ≤ ENNReal.ofReal δ →
    let U : JetKernel (A.cutoff v).shell.p := hp ▸ E.toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U S.s.val v.2.val
    ∀ ε ρ : ℝ, 0 < ε → ε ≤ r → 0 ≤ ρ →
      let s := infraredScale (criticalHalfCutoff (A.cutoff v)).shell 0
      let B := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (A.cutoff v) V H j)
      CoefficientRgSampledTwoHistoryBounds
        (fun H j => B H j - coefficientRgSampledTerminalFlat (A.cutoff v) H j) s ε ρ δ C ∧
      CoefficientRgSampledTwoHistoryBounds B s ε ρ δ C

/-- Use the already selected physical endpoint budget in the two-history
calculus. A reciprocal degree ceiling that covers both calculi suffices.
The compensated seed, half-chart forcing and common activity radius
remain the ones of the original tuning chart. -/
theorem HmsosI103SampledPhysicalTwoHistoryAt.forcing_of_selectedEndpoint
    {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    {A : HmsosI103SampledPhysicalChartAt I S} {K : JetFlowConstants}
    {εdeg εframe : ConditionalRGDegreeParameter} {κ : {u : ℝ // 0 < u}} {r C : ℝ}
    (h : HmsosI103SampledPhysicalTwoHistoryAt A K εdeg r C)
    (hDeg : εframe.val ≤ εdeg.val) (hκ : K.κ ≤ κ.val)
    (v : I × DressedSourceParameter S.s.val S.b.val)
    (E : RenormalizedQuasiparticleInteraction) (hp : E.fermiPoint = (A.cutoff v).shell.p)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδK : δ ≤ K.ε₀)
    (hEndpoint : conditionalRGInfraredEndpointNorm εframe S.s κ E.kernel ≤ ENNReal.ofReal δ) :
    let U : JetKernel (A.cutoff v).shell.p := hp ▸ E.toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U S.s.val v.2.val
    ∀ ε ρ : ℝ, 0 < ε → ε ≤ r → 0 ≤ ρ →
      CoefficientRgSampledTwoHistoryBounds
        (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (A.cutoff v) V H j))
        (S.s.val / 2) ε ρ δ C := by
  intro U V ε ρ hε hεr hρ
  have hEnd := (conditionalRGInfraredEndpointNorm_le_of_tuningWeights
    (s := S.s) (κ := ⟨K.κ, K.κ_pos⟩) hDeg hκ E.kernel).trans hEndpoint
  have hs : (A.cutoff v).shell.dStar = S.s := (A.physical_chart v).1.trans (S.s_eq (A.weight v))
  have hHalf : infraredScale (criticalHalfCutoff (A.cutoff v)).shell 0 = S.s.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ]
    simp [infraredScale, hs]
  rw [← hHalf]
  exact (h v E hp δ hδ hδK hEnd ε ρ hε hεr hρ).2

end TiltedIsing.Impl.Transfer
