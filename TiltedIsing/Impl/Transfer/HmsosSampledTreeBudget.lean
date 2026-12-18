-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedSignedTrees
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # The sampled tree field from the common physical shell budget -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

/-- A sufficiently small sampled history with the common shell and
initial trim estimates has the signed tree representation at every scale.
The history radius depends only on the chosen calculus and applies to the
actual chart trim, including the untrimmed successor beta readout (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem hmsosI103SampledTreeRepresentation_of_commonCalculus
    (C : JetFlowConstants) (hCalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ C.ε₀ ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
      (ε δ κ ρ : ℝ), 0 ≤ δ → δ ≤ ε → ε ≤ η → κ ≤ C.κ → 0 ≤ ρ → ρ ≤ C.ρ →
      (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
      (∀ j, ‖H.normalization j - 1‖ ≤ ε) →
      (∀ j, ((H.localCoefficients j).magnitude : ℝ) ≤ ε) →
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
        C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
      ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g H V κ ρ j := by
  obtain ⟨η, hη, hη₀, hSmall⟩ := referencePlanar_preabsorption_smallness C
  refine ⟨η, hη, hη₀, ?_⟩
  intro D g H V ε δ κ ρ hδ hδε hε hκ hρ hρle hShell hNorm hLocal hInitial j
  have hε₀ := hε.trans hη₀
  have hε96 : ε ≤ 1 / 96 := hε₀.trans (C.epsilon_le.trans (min_le_left _ _))
  have hCρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hControl (k : ℕ) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (g k)) C.κ (infraredScale D.shell k) C.c₁ C.cΓ) :=
    (hShell k).1.2
  have hFlow : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H j ε δ := by
    refine ⟨hδε, hε₀, ?_, fun k _ => hNorm k, ?_, ?_, fun k _ => hLocal k,
      fun k _ => hSmall ε δ hδ hδε hε k⟩
    · intro k _
      exact (Classical.choice (hControl k)).oneStepEstimate C.ρ ε _ hCρ hε96
    · intro k _
      linarith [jetSharp_normalization_reserve _ ((hNorm k).trans hε96), C.gram_reserve]
    · intro k _ K
      have hValid := (lastMode_commonF54SamplingKernel_eq_on_chart D (k + 1)).2.2.mpr
        (jetF54SamplingKernel_valid D (k + 1))
      have ht := @JetFlowCalculusBounds.trim_bound lastMode_commonF54SamplingKernel C hCalc
        D.shell k hValid D.shell.p K
      simpa only [lastMode_commonF54Trim_eq_on_chart, infraredScale_succ] using ht
  refine sourceRG_sampledTreeRepresentation_of_shellControl D g H V C j hδ
    hκ hρ hρle hFlow (fun k _ => hControl k) ?_ j le_rfl
  simpa only [lastMode_commonF54Trim_eq_on_chart] using hInitial

end TiltedIsing.Impl.Transfer
