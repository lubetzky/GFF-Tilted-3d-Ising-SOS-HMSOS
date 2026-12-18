-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCausalEndpointOrdinary
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- Apply the finite-prefix ordinary estimate at each depth with the same
coldness parameter. Both norms use the sampled weights and the same
compensated endpoint as the causal matched flow. -/
theorem nativePrepared_allOrdinaryCaps_of_causalEndpoint
    (support : ℝ) (hSupport : 0 < support) :
    ∃ S κmax : ℝ, 0 < S ∧ 0 < κmax ∧
    ∀ (C : JetFlowConstants),
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C → C.κ ≤ κmax →
    ∀ B : ℝ, 0 ≤ B →
    ∃ d₀ M : ℝ, 0 < d₀ ∧ 0 < M ∧
    ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support → T.scale.val ≤ S → T.IsMatched →
    ∀ {κ ρ r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
    flow.FlowIsCausal → flow.initialInteraction = T.compensated →
    0 ≤ r → flow.UniformBounds B r → flow.dBeta ≤ d → d ≤ d₀ →
    let D := T.native
    let s := infraredScale D.shell
    T.compensated.normAt (2 * C.κ) (2 * C.ρ) (s 0) ≤ ENNReal.ofReal (2 * (B + 1) * d) →
    SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    ∀ j, (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription T.compensated j).normAt
        C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d) := by
  obtain ⟨S, κmax, hS, hκmax, hChoose⟩ := nativePrepared_stoppedOrdinaryCaps_of_causalEndpoint support hSupport
  refine ⟨S, κmax, hS, hκmax, ?_⟩
  intro C hC hκ B hB
  obtain ⟨e₀, M, he₀, hM, hCaps⟩ := hChoose C hC hκ
  let K := 2 * (B + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨e₀ / K, M * K, div_pos he₀ hK, mul_pos hM hK, ?_⟩
  intro F β x y hb hx w d T hSupportT hScale hMatched κ ρ r flow hCausal hV hr hFlow hDecay hd₀
    D s hSeed hWide hShell j
  have hd := flow.dBeta_pos.trans_le hDecay
  have hSmall : K * d ≤ e₀ := by simpa only [mul_comm] using (le_div_iff₀ hK).mp hd₀
  have hLocal : 2 * B * flow.dBeta ≤ K * d := calc
    _ ≤ 2 * B * d := mul_le_mul_of_nonneg_left hDecay (by positivity)
    _ ≤ K * d := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hd.le
  have h := hCaps T hSupportT hScale hMatched flow hCausal hV hB hr hFlow j (K * d)
    (mul_pos hK hd) hSmall hLocal hSeed (fun _ => hWide) (fun k _ => hShell k) j le_rfl
  simpa only [mul_assoc] using h

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
