-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.MatchedBulkFlowFixedPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The compact-uniform matching step on the physical chart -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology

/-- The physical quadratic readout, the tuned history, and the first-step
self-energy and differential on the same chart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
structure CoefficientRgMatchedChartJets where
  physical : PhysicalChartParameter → SourceCriticalHistory
  tuned : PhysicalChartParameter → SourceCriticalHistory
  selfEnergy : PhysicalChartParameter → ℂ
  gradient : PhysicalChartParameter → ℂ × ℂ

/-- Local identities and estimates for matching at a fixed temperature,
on the physical parameter ball of the shared constants. -/
structure CoefficientRgMatchedChartJetInputs
    (MP : CoefficientRgMatchedFlowParameters) (J : CoefficientRgMatchedChartJets)
    (C d : ℝ) : Prop where
  real : ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
    SourceCriticalHistoryReal (J.physical y) ∧ SourceCriticalHistoryReal (J.tuned y)
  physical : ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
    criticalPlusQuadratic ((J.physical y).q 0) =
      y + matchedBulkFlowCorrection MP.s₀.val (J.selfEnergy y) (J.gradient y)
  tunedContinuous : ContinuousOn (fun y => criticalPlusQuadratic ((J.tuned y).q 0))
    {y | physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val}
  selfEnergyContinuous : ContinuousOn J.selfEnergy
    {y | physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val}
  gradientContinuous : ContinuousOn J.gradient
    {y | physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val}
  tunedSmall : ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
    ‖criticalPlusQuadratic ((J.tuned y).q 0)‖ ≤ C * d
  firstStepSmall : ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
    MP.s₀.val⁻¹ * ‖J.selfEnergy y‖ + ‖J.gradient y‖ ≤ d

/-- One constant record and one tuned-jet bound serve the compact weight
set. For each actual slice, the chart data are available and agreement
of the quadratic jets certifies a causal matched-flow member
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def CoefficientRgMatchedUniformConstructionInputs [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet) : Prop :=
  ∃ (MP : CoefficientRgMatchedFlowParameters) (C β₁ : ℝ),
    0 < MP.bStar ∧ 0 ≤ C ∧
    ∀ β : ℝ, β₁ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange), ∀ w ∈ W.weights,
        let d := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
        ∃ J : CoefficientRgMatchedChartJets, CoefficientRgMatchedChartJetInputs MP J C d ∧
          ∀ y, physicalChartParameterNorm y ≤ MP.bStar * MP.s₀.val →
            (J.physical y).q 0 = (J.tuned y).q 0 →
            ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
              O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w ∧
                O.flow.history.q 0 = (J.tuned y).q 0

/-- The common threshold for the Brouwer ball follows from the same
decay function used in the matched output (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgMatchedFlowParameters.eventually_matchingChartMargin
    (MP : CoefficientRgMatchedFlowParameters) (hb : 0 < MP.bStar) (M : ℝ) :
    ∀ᶠ β : ℝ in atTop,
      M * (MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))) <
        MP.bStar * MP.s₀.val := by
  have hp : Tendsto (fun β : ℝ => Real.rpow β (2 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hd : Tendsto (fun β : ℝ => MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos MP.cd_pos))).const_mul MP.Cd
  have hM : Tendsto (fun β : ℝ =>
      M * (MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul M
  exact hM.eventually_lt_const (mul_pos hb MP.s₀.property)

/-- The Brouwer construction is local to the chosen temperature-indexed
family and compact weight set. -/
theorem matchedBulkFlowUniformAt_of_constructionInputs [LinearOrder FieldOccurrence]
    (hB : BrouwerFixedPointInput)
    {F : TemperatureIndexedFamily (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    (h : CoefficientRgMatchedUniformConstructionInputs F W) :
    ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ w ∈ W.weights,
        ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w := by
  obtain ⟨MP, C, β₁, hb, hC, hdata⟩ := h
  let M := 3 * (C + 1) + 1
  have hM : 3 * (C + 1) < M := by dsimp [M]; linarith
  have hMn : 0 ≤ M := by dsimp [M]; linarith
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp (MP.eventually_matchingChartMargin hb M)
  refine ⟨MP, max 1 (max β₁ β₂), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ hβr ξ hξ w hw
  have hβ' := (le_max_right (1 : ℝ) (max β₁ β₂)).trans hβ
  let d := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
  have hd : 0 ≤ d := mul_nonneg MP.Cd_pos.le (Real.exp_pos _).le
  have hmargin : M * d < MP.bStar * MP.s₀.val := hβ₂ β ((le_max_right _ _).trans hβ')
  obtain ⟨J, hJ, hcert⟩ := hdata β ((le_max_left _ _).trans hβ') hβr ξ hξ w hw
  obtain ⟨y, hy, he⟩ := matchedBulkFlow_initialQuadratic_of_brouwer hB MP.s₀.val MP.bStar
    d M C MP.s₀.property hd hM hMn hmargin J.physical J.tuned J.selfEnergy J.gradient
    hJ.real hJ.physical hJ.tunedContinuous hJ.selfEnergyContinuous hJ.gradientContinuous
    hJ.tunedSmall hJ.firstStepSmall
  obtain ⟨D, O, hO, _⟩ := hcert y (hy.trans hmargin.le) he
  exact ⟨D, O, hO⟩

/-- Physical moving charts with shared constants give matched quadratic
data at every large temperature with one choice of the threshold. -/
theorem matchedBulkFlowUniform_of_constructionInputs [LinearOrder FieldOccurrence]
    (hB : BrouwerFixedPointInput)
    (h : ∀ F W, CoefficientRgMatchedUniformConstructionInputs F W) :
    MatchedBulkFlowUniformStatement :=
  fun F W => matchedBulkFlowUniformAt_of_constructionInputs hB (h F W)

/-! ## Statement

The physical and tuned initial jets and their first-integration correction
are from the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. The parameters are selected before the slice,
sector parameter, and weight. The common margin follows from the fixed
decay function. The conditional theorem uses the Brouwer input
and applies the physical certification at agreement of the quadratic data.
-/

end TiltedIsing.Impl.RG
