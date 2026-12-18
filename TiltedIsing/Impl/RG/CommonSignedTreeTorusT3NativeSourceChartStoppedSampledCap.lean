-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsAction
import all TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness

/-! # Ordinary sampled input bounds through the physical stopping shell -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Transfer
open scoped ENNReal

/-- The sampled preabsorption estimate needs shell bounds, local magnitudes and
normalization ratios only through the stopping shell. The linear bound is
uniform in that shell and uses the actual sampled input (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGSourceFreeInput_stoppedCap_of_smallHistory
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (J : ℕ)
      (e δ : ℝ), 0 ≤ δ → δ ≤ e → e ≤ r →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
        C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
      (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
      (∀ j ≤ J, ‖H.normalization j - 1‖ ≤ e) →
      (∀ j ≤ J, (H.localCoefficients j).magnitude ≤ e) →
      ∀ j ≤ J, (sourceRGSourceFreeInput D g H V j).normAt C.κ C.ρ (infraredScale D.shell j) ≤
        ENNReal.ofReal (B * e) := by
  obtain ⟨r₀, hr₀, hrC, hSmall⟩ := referencePlanar_preabsorption_smallness C
  let B := C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2
  have hDecay : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    exact div_nonneg (by positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos])
      (sub_nonneg.mpr hDecay.le)
  have hB : 0 < B := by
    dsimp only [B, JetFlowConstants.CLoc]
    positivity [C.cS_pos]
  refine ⟨min r₀ 1, B, lt_min hr₀ one_pos, hB, ?_⟩
  intro D g H V J e δ hδ hδε he hSeed hShell hNorm hLocal j hj
  have he' := he.trans (min_le_left _ _)
  have he₀ := he'.trans hrC
  have he96 := he₀.trans (C.epsilon_le.trans (min_le_left _ _))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hFlow : ReferencePlanarP115MarkedTreeFlow D C (sourceRGIntegration D g) H J e δ := by
    refine ⟨hδε, he₀, ?_, hNorm,
      referencePlanar_markedTree_normalization_reserve C H J e he₀ hNorm,
      ?_, hLocal, fun k _ => hSmall e δ hδ hδε he' k⟩
    · intro k hk
      exact (hShell k hk).1.2.some.oneStepEstimate C.ρ e (H.normalization k) hρ he96
    · intro k _ K
      rw [← infraredScale_succ, ← lastMode_commonF54Trim_eq_on_chart]
      exact @JetFlowCalculusBounds.trim_bound lastMode_commonF54SamplingKernel C hC D.shell k
        ((lastMode_commonF54SamplingKernel_eq_on_chart D (k + 1)).2.2.mpr
          (jetF54SamplingKernel_valid D (k + 1))) D.shell.p K
  have hInitial : (∑' _ : Unit, (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0)) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hSeed
  obtain ⟨hSum, hMass⟩ := sampledInput_eq_and_bound_of_flow D g H V C J e δ hδ
    hFlow hInitial (fun k hk => (hShell k hk).1.2) j hj
  change (sourceRGSampledSourceFreeInput D g H V j).normAt _ _ _ ≤ _
  rw [← hSum]
  exact ((JetKernel.tsum_normAt_le _ _ _ _).trans hMass).trans (ENNReal.ofReal_le_ofReal
    (packetFive_preabsorption_linear_cap C hδ hδε he₀ (he.trans (min_le_right _ _)) j))

end TiltedIsing.Impl.RG
