-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
public import TiltedIsing.Impl.Transfer.HmsosLeafSectorReduction
import Mathlib.Tactic

/-! # Fixed-zero tuning on the selected sampled carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Filter Lozenge RG

/-- The counterpart of `TuneAt`, at the identical tuple and with
its temperature and density quantifiers. Only the tuned output carrier
uses the sampled recursion (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
@[expose] def HmsosI103SampledTuneAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
  let F := FH K hK
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
    ∀ ρ : OpenDensitySimplex, ρ ∈ Q →
      ∃ w : LiquidHoneycombWeights, ∃ P : PhysicalDispersionSetup,
        CoefficientRgSampledTunedOutput (F.slice β) β hβ ξ
          (coefficientRgMemSliceParameterRange F hξ β) MP ρ C₀ c₀ C₁ w P

/-- The certified Brouwer point on the selected chart, including the
compensated initial interaction and its tie to the common first step
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
@[expose] def HmsosI103SampledBrouwerMembersAt
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    (MP : CoefficientRgMatchedFlowParameters) (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    (M : ℝ) : Prop :=
  let F := FH K hK
  ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange), ∀ ρ : Q,
    ∃ y : DressedSourceParameter S.s.val S.b.val,
      physicalChartParameterNorm y.val ≤ M * coefficientRgMovingScale MP.Cd MP.cd β ∧
      let t := (ρ, y)
      let w := (A.weight t).val.toLiquidHoneycombWeights
      let ξβ := coefficientRgMemSliceParameterRange F hξ β
      ∃ (U : JetKernel (A.cutoff t).shell.p)
        (O : CoefficientRgSampledMatchedBulkFlowOutput (A.cutoff t) MP.κ MP.ρ),
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ ξβ w ∧
        O.InitialFromCompensated U S.s.val y.val ∧
        O.TiedToMatchedMemberAt (F.slice β) β hβ ξ ξβ w MP.s₀ MP.bStar MP.a MP.c MP.r
          S.constants (S.familyAt (A.weight t) MP.s₀ MP.bStar hs hb)

/-- Certified matching points on the common selected first step supply
sampled `TuneAt`. The same scalar record, weight family and cutoff apply
before choosing the temperature, sector, density and chart point
(Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.sampledTuneAt_of_certifiedMembers
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    (MP : CoefficientRgMatchedFlowParameters) (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    {M : ℝ} :
    let F := FH K hK
    (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange), ∀ ρ : Q,
      ∃ y : DressedSourceParameter S.s.val S.b.val,
        physicalChartParameterNorm y.val ≤ M * coefficientRgMovingScale MP.Cd MP.cd β ∧
        let t := (ρ, y)
        let w := (A.weight t).val.toLiquidHoneycombWeights
        let ξβ := coefficientRgMemSliceParameterRange F hξ β
        ∃ O : CoefficientRgSampledMatchedBulkFlowOutput (A.cutoff t) MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ ξβ w ∧
          O.TiedToMatchedMemberAt (F.slice β) β hβ ξ ξβ w MP.s₀ MP.bStar MP.a MP.c MP.r
            S.constants (S.familyAt (A.weight t) MP.s₀ MP.bStar hs hb)) →
    HmsosI103SampledTuneAt K hK Q MP MP.Cd MP.cd (A.deviationBound * M) := by
  intro F hMembers
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp hMembers
  refine ⟨max 1 β₁, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ hRange ξ hξ ρ hρ
  obtain ⟨y, hy, O, hO, _⟩ := hβ₁ β ((le_max_right _ _).trans hβ) hRange ξ hξ ⟨ρ, hρ⟩
  exact ⟨_, _, A.tunedOutput_of_member (⟨ρ, hρ⟩, y) O hy hO⟩

/-- Read the tuned dispersion and its deviation from the certified
Brouwer member on the common first step. -/
theorem HmsosI103SampledTuningChartAt.sampledTuneAt_of_brouwerMembers
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    (MP : CoefficientRgMatchedFlowParameters) (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    {M : ℝ} (h : HmsosI103SampledBrouwerMembersAt K hK A MP hs hb M) :
    HmsosI103SampledTuneAt K hK Q MP MP.Cd MP.cd (A.deviationBound * M) := by
  apply A.sampledTuneAt_of_certifiedMembers K hK MP hs hb
  filter_upwards [h] with β hβ
  intro hb ξ hξ ρ
  obtain ⟨y, hy, U, O, hO, hU, hTie⟩ := hβ hb ξ hξ ρ
  exact ⟨y, hy, O, hO, hTie⟩

end TiltedIsing.Impl.Transfer
