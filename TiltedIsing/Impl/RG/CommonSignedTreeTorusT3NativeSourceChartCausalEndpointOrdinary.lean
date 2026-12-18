-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCausalEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedLocalCaps

/-! # Stopped ordinary caps on the certified endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- A causal output on the supplied compensated endpoint supplies the
local cap needed for both stopped ordinary representatives. The size
allowance and both norm constants precede the endpoint and the stop. -/
theorem nativePrepared_stoppedOrdinaryCaps_of_causalEndpoint
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S κmax : ℝ, 0 < S ∧ 0 < κmax ∧
    ∀ (C : JetFlowConstants),
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C → C.κ ≤ κmax →
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      T.support = support → T.scale.val ≤ S → T.IsMatched →
    ∀ {κ ρ C₀ r₀ : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
    M.FlowIsCausal → M.initialInteraction = T.compensated →
    0 ≤ C₀ → 0 ≤ r₀ → M.UniformBounds C₀ r₀ →
    ∀ (J : ℕ) (e : ℝ), 0 < e → e ≤ r → 2 * C₀ * M.dBeta ≤ e →
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    V.normAt (2 * C.κ) (2 * C.ρ) (s 0) ≤ ENNReal.ofReal e →
    (0 < J → SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0)) →
    (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    ∀ j ≤ J, (PhysicalT2BulkHistory.input A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (B * e) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription V j).normAt C.κ C.ρ (s j) ≤
        ENNReal.ofReal (B * e) := by
  obtain ⟨S, κmax, hS, hκmax, hCaps⟩ :=
    nativePrepared_stoppedOrdinaryCaps_of_seedReserve_and_localCaps support hsupport
  refine ⟨S, κmax, hS, hκmax, ?_⟩
  intro C hC hκ
  obtain ⟨r, B, hr, hB, hOrdinary⟩ := hCaps C hC hκ
  refine ⟨r, B, hr, hB, ?_⟩
  intro F β x y hb hx w d T hSupport hScale hT κ ρ C₀ r₀ M hCausal hEndpoint hC₀ hr₀ hM
    J e he heR hSize D A V s hSeed hWide hShell
  exact hOrdinary T hSupport hScale hT J e he heR hSeed hWide hShell fun j _ =>
    ((T.prescription_caps_of_causalEndpoint hT M hCausal hEndpoint hC₀ hr₀ hM j).2).trans hSize

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
