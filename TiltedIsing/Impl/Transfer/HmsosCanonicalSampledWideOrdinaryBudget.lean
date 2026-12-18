-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate
import TiltedIsing.Impl.Transfer.HmsosSampledBulkOrdinaryBudget
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # The wide planar ordinary norm for the sampled comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped ENNReal Topology

/-- The causal ordinary endpoint estimate at the wider calculus weights.
The temperature threshold is uniform over the matched members, and the
same wide shell bounds and initial trim used for the fixed marks supply
the two analytic inputs (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem sampledBulkOrdinaryBudget_of_wideCalculus
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (MP : CoefficientRgMatchedFlowParameters)
    (Cv : JetFlowConstants) (hCalcV : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cv) :
    ∃ Kord > 0, ∀ᶠ β : ℝ in atTop,
      ∀ [LinearOrder FieldOccurrence] (hβ : β ∈ (F.slice β).betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange) (w : LiquidHoneycombWeights)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w →
        (∀ j, SourceRGShellBounds D j Cv.κ Cv.c₁ Cv.cΓ (O.normalizedShells j)) →
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ O.initialInteraction D.shell 0).normAt
          Cv.κ Cv.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * Cv.cS * O.dBeta) →
        ∀ j,
          let s := infraredScale D.shell j
          let U := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
            O.initialInteraction j
          U.FiniteAt Cv.κ Cv.ρ s ∧
            (U.normAt Cv.κ Cv.ρ s).toReal ≤ Kord * coefficientRgMovingScale MP.Cd MP.cd β := by
  let Bhist := max 1 MP.C
  obtain ⟨Kord, ηOrd, hKord, hηOrd, _, hOrd⟩ :=
    sampledBulkOrdinaryBudget_of_causal_and_initialTrim Cv hCalcV Bhist MP.rDecay
      (le_max_left _ _) MP.rDecay_pos
  have hSmall : ∀ᶠ β : ℝ in atTop, coefficientRgMovingScale MP.Cd MP.cd β ≤ ηOrd := by
    filter_upwards [(firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos).eventually
      (gt_mem_nhds hηOrd)] with β hβ
    exact hβ.le
  refine ⟨Kord, hKord, ?_⟩
  filter_upwards [hSmall] with β hSmall
  intro _ hβ ξ hξ w D O hMember hShell hTrim j
  obtain ⟨hβO, _, hCd, hcd, _, _, _, hUniform, _, hCausal, _⟩ := hMember
  have hRate : O.dBeta = coefficientRgMovingScale MP.Cd MP.cd β := by
    rw [O.dBeta_eq, hβO, hCd, hcd]
    simp only [coefficientRgMovingScale, neg_mul]
  have hC : MP.C * O.dBeta ≤ Bhist * O.dBeta :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) O.dBeta_pos.le
  have hHist : O.UniformBounds Bhist MP.rDecay :=
    ⟨hUniform.1.trans hC,
      fun j => (hUniform.2.1 j).trans (mul_le_mul_of_nonneg_right hC (by positivity)),
      hUniform.2.2.1.trans hC,
      fun j => (hUniform.2.2.2 j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  have hBudget := hOrd O hCausal hHist (hRate ▸ hSmall) hShell hTrim j
  exact ⟨hBudget.1, hRate ▸ hBudget.2.1⟩

/-- The source-free planar kernel at the same reserve weights as the
marked kernel, on every sufficiently cold member of the certified family.
The full degree is measured before periodization or contraction. -/
theorem HmsosFiniteSourceCertificate.ordinaryAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ (Kord βOrd : ℝ), 0 < Kord ∧
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βOrd ≤ β →
        ∀ hβ ξ hξ w hw j,
          let Q := B.bulk β hlarge hβ ξ hξ w hw
          let D := Q.cutoff
          let s := infraredScale D.shell j
          let U := sourceRGSourceFreeInput D Q.matched.normalizedShells
            Q.matched.prescribedHistory Q.matched.initialInteraction j
          U.FiniteAt h.data.reserve.κ.val h.data.reserve.ρ.val s ∧
            (U.normAt h.data.reserve.κ.val h.data.reserve.ρ.val s).toReal ≤
              Kord * coefficientRgMovingScale B.MP.Cd B.MP.cd β := by
  obtain ⟨Kord, hKord, hOrd⟩ := h.data.ordinary
  obtain ⟨βOrd, hOrd⟩ := eventually_atTop.mp hOrd
  exact ⟨Kord, βOrd, hKord, fun β hlarge hβOrd => hOrd β hβOrd hlarge⟩

end TiltedIsing.Impl.Transfer

end
