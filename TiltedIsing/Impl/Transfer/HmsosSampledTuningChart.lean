-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledTunedOutput
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.Transfer.HmsosSampledFixedZeroSelection

/-! # Fixed-zero tuning geometry at the first step used by the frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The fixed-zero chart on one selected first step. The quadratic
parameter and the weight together determine the displayed dispersion.
The weight coordinates vary continuously and the zero set is prescribed
throughout the chart (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
structure HmsosI103SampledTuningChartAt
    (Q : Set OpenDensitySimplex)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) where
  deviationBound : ℝ
  deviationBound_pos : 0 < deviationBound
  weight : Q × DressedSourceParameter S.s.val S.b.val → W
  weight_continuous : Continuous (fun t => coefficientRgLiquidWeightCoordinates
    (weight t).val.toLiquidHoneycombWeights)
  parameter : ∀ t, DressedSourceParameter (S.exactZero (weight t)).s₀.val
    (S.exactZero (weight t)).bStar
  parameter_eq : ∀ t, (parameter t).val = t.2.val
  cutoff : Q × DressedSourceParameter S.s.val S.b.val → AdaptedInfraredCutoffData
  physical_chart : ∀ t, S2PhysicalChart (S.exactZero (weight t)).toFast (parameter t) (cutoff t)
  symbol_at_prescribed : ∀ t, kasteleynSymbol (weight t).val.toLiquidHoneycombWeights
    (coefficientRgOrientedFermiMomentum t.1.val) = (S.s.val : ℂ) * t.2.val.1
  zeros : ∀ t, let P := sourceFastSetup (S.exactZero (weight t)).toFast (parameter t)
    ∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
      k = coefficientRgOrientedFermiMomentum t.1.val ∨
        k = -coefficientRgOrientedFermiMomentum t.1.val
  deviation : ∀ t, let P := sourceFastSetup (S.exactZero (weight t)).toFast (parameter t)
    ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
      coefficientRgLiquidWeightRatioDistance (weight t).val.toLiquidHoneycombWeights t.1.val +
        CoefficientRgDressedDispersionC3Deviation P t.1.val j k ≤
      deviationBound * physicalChartParameterNorm t.2.val

/-- A sampled matched member at the selected chart point provides a
tuned output. Its deviation uses the compact chart bound and the size
bound of that very quadratic parameter (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.tunedOutput_of_member
    [order : LinearOrder FieldOccurrence]
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {MP : CoefficientRgMatchedFlowParameters}
    (t : Q × DressedSourceParameter S.s.val S.b.val)
    (O : CoefficientRgSampledMatchedBulkFlowOutput (A.cutoff t) MP.κ MP.ρ) {M : ℝ}
    (hSize : physicalChartParameterNorm t.2.val ≤ M * coefficientRgMovingScale MP.Cd MP.cd β)
    (hMember : O.IsMatchedFlowMember MP F β hβ ξ hξ (A.weight t).val.toLiquidHoneycombWeights) :
    CoefficientRgSampledTunedOutput F β hβ ξ hξ MP t.1.val MP.Cd MP.cd (A.deviationBound * M)
      (A.weight t).val.toLiquidHoneycombWeights
      (sourceFastSetup (S.exactZero (A.weight t)).toFast (A.parameter t)) := by
  refine ⟨⟨A.cutoff t, O, (A.physical_chart t).2.2.1, order, hMember⟩,
    A.zeros t, fun j hj k hk => ?_⟩
  rw [mul_assoc]
  exact (A.deviation t j hj k hk).trans (mul_le_mul_of_nonneg_left hSize A.deviationBound_pos.le)

end TiltedIsing.Impl.Transfer
