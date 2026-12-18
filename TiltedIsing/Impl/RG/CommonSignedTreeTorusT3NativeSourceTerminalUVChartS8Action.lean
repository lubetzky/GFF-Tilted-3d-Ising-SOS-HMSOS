-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
import TiltedIsing.Impl.RG.CriticalFlowUniformOriginalComparison
import TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- Identify the original and sampled action on a tied causal trajectory
using its ordinary endpoint, trim and primitive shell budgets. -/
theorem nativeAction_eq_sampled_of_causalMatch_and_budgets
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ rCmp > 0,
    ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d)
      {κ ρ B r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
    T.compensated = M.initialInteraction → T.history = M.flow.history →
    T.normalization.Z = M.referenceNormalization → M.FlowIsCausal →
    T.compensated.PhysicalReal → 0 ≤ B → 0 ≤ r → M.UniformBounds B r →
    (∀ k, criticalComplexScalarHistory T.native (fun j => (T.history.lambda j : ℂ)) k =
      (T.normalization.z k : ℂ)) →
    ∀ e δ : ℝ, 0 ≤ δ → δ ≤ e → e ≤ rCmp → B * M.dBeta ^ 2 ≤ e → 2 * B * M.dBeta ≤ e →
    let V := T.compensated
    let D := T.native
    let s := infraredScale D.shell
    let θ := Real.sqrt 2 * C.κ
    V.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal e →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
      ENNReal.ofReal (3*C.cS*δ) →
    (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (T.shells k)) →
    SourceRGShellBounds D 0 θ C.c₁ C.cΓ (T.shells 0) →
    ∀ k, Quotient.mk (sourceRGActionSetoid D k)
      (PhysicalT2BulkHistory.normalized (movingNativeChart T.outer) V k) =
      coefficientRgSampledIntegratedAction D T.shells T.prescription V k := by
  obtain ⟨rCmp, hrCmp, hCompare⟩ :=
    physicalPacketFour_uniformOriginalComparison_of_matchedBudgets C hC
  refine ⟨rCmp, hrCmp, ?_⟩
  intro F β x y hb hx w d T κ ρ B r M hV hH hZ hCausal hReal hB hr hBounds hScalar
    e δ hδ hδe he hRatio hLoc V D s θ hOrd hTrim hShell hShell₀
  obtain ⟨t, coords, hHistReal, hForward, hInitial, hHist, _, _, _, _, _⟩ := hCausal
  have hHistory : T.history = sourceCriticalHistoryOfCoordinates t coords := hH.trans hHist
  have hRealHist : SourceCriticalHistoryReal T.history := hHistory.symm ▸ hHistReal
  have hStep : SourceCriticalForwardStep
      (sourceSampledCausalCriticalBeta T.native T.compensated) T.history := by
    rw [hHistory, hV]
    exact hForward
  have hInit : T.initialReadout = (sourceCriticalPrescribedHistory T.history
      (fun j => 1 + (T.normalization.z (j + 1) : ℂ))).localCoefficients 0 := by
    unfold Packet8NativeTrajectoryAt.initialReadout Packet8NativeTrajectoryAt.normalization
    rw [hHistory, hV]
    exact hInitial
  have hCaps k := T.prescription_caps_of_matched M hH hZ hB hr hBounds k
  exact hCompare (movingNativeChart T.outer) V T.history hReal hRealHist hStep
    e δ hδ hδe he hOrd hTrim hInit hScalar (fun k => (hCaps k).1.trans hRatio)
    (fun k => (hCaps k).2.trans hLoc) hShell hShell₀

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
