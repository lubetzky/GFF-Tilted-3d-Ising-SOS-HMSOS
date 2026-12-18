-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOrdinaryBudget
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeEndpointTrim
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The ordinary source endpoint from the matched member's reserves -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers
open scoped ENNReal

/-- The initial trimmed endpoint and the ordinary differentiated input
use the same receiving calculus. Its running budget follows from
the normalization and local coefficients of the matched member, with
one large-temperature threshold for the class (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOrdinaryBudget_eventually_of_selectedTrim
    [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds Transfer.lastMode_commonF54SamplingKernel C) :
    ∃ A > 0, ∀ᶠ β : ℝ in atTop,
      ∀ {S : RGAdmissible (ℝ × ℝ)} {hβ : β ∈ S.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ S.parameterRange} {w : LiquidHoneycombWeights}
        {D : AdaptedInfraredCutoffData} (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP S β hβ ξ hξ w →
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (O.normalizedShells j)) →
        (@JetKernel.trim Transfer.lastMode_commonF54SamplingKernel _ O.initialInteraction
          D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0) ≤
          ENNReal.ofReal (3 * C.cS * O.dBeta) →
        ∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
          O.initialInteraction j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
          ENNReal.ofReal (A * O.dBeta) := by
  let B := max 1 MP.C
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨A, hA, hOrdinary⟩ :=
    hmsosSampledOneSourceOrdinaryBudget_of_initialTrim C hcalc hB MP.rDecay_pos
  let rate (β : ℝ) := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
  have hRate : Tendsto rate atTop (nhds 0) :=
    firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hSmall : 0 < min 1 (C.ε₀ / (2 * B)) :=
    lt_min one_pos (div_pos C.epsilon_pos (by linarith))
  refine ⟨A, hA, ?_⟩
  filter_upwards [hRate.eventually_le_const hSmall] with β hRate
  intro S hβ ξ hξ w D O hMember hShell hTrim j
  obtain ⟨hβO, _, hCd, hcd, _, _, _, hUniform, _, hCausal, _⟩ := hMember
  have hEq : O.dBeta = rate β := by rw [O.dBeta_eq, hβO, hCd, hcd]
  have hDecay : O.dBeta ≤ min 1 (C.ε₀ / (2 * B)) := hEq.symm ▸ hRate
  have hsmall : 2 * B * O.dBeta ≤ C.ε₀ := by
    rw [mul_comm (2 * B)]
    exact (le_div_iff₀ (by linarith : 0 < 2 * B)).mp (hDecay.trans (min_le_right _ _))
  have hUniform' : O.UniformBounds B MP.rDecay := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 MP.C) O.dBeta_pos.le
    exact ⟨hUniform.1.trans h,
      fun j => (hUniform.2.1 j).trans (mul_le_mul_of_nonneg_right h (by positivity)),
      hUniform.2.2.1.trans h,
      fun j => (hUniform.2.2.2 j).trans (mul_le_mul_of_nonneg_right (le_max_right 1 MP.C) (sq_nonneg _))⟩
  obtain ⟨hFinite, hNorm⟩ := hOrdinary O hCausal hUniform'
    (O.hasCausalNormalization_of_flowIsCausal hCausal hUniform') O.dBeta_pos.le
    (hDecay.trans (min_le_left _ _)) hsmall hShell hTrim j
  rw [← ENNReal.ofReal_toReal hFinite.ne]
  exact ENNReal.ofReal_le_ofReal hNorm

end TiltedIsing.Impl.RG
