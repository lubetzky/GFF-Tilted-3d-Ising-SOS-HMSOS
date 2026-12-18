-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

local instance s8MatchedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Recover the matched trajectory on the S-8 point from the causal sampled
flow, the complex reference-scalar identification and the action comparison
with the original chart recursion. -/
theorem S8SelectorPoint.exists_matchedNativeTrajectory_of_causalMatch_and_action
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    {κ ρ C r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput
      (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))) κ ρ)
    (hV : M.initialInteraction = p.kernel hw) (hReal : (p.kernel hw).PhysicalReal)
    (hM : M.FlowIsCausal) (hBounds : M.UniformBounds C r) (hSmall : C * M.dBeta ^ 2 < 1/96) :
    let A := movingNativeChart (S.P.O p.i p.y)
    let D := physicalNativeShellChart A
    let H := M.flow.history
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ)) j = (R.z j : ℂ)) →
    (∀ j, Quotient.mk (sourceRGActionSetoid D j)
      (PhysicalT2BulkHistory.normalized A (p.kernel hw) j) = M.flow.action.action j) →
    ∃ c : SourceCriticalCoordinates,
      let T := p.toNativeTrajectory hm c
      T.IsMatched ∧ T.compensated = M.initialInteraction ∧
      T.history = M.flow.history ∧ T.normalization.Z = M.referenceNormalization ∧
      T.shells = M.normalizedShells ∧ T.prescription = M.prescribedHistory := by
  intro A D H R hScalar hAction
  obtain ⟨c, hComp, hH, hZ, hShell, hPresc⟩ :=
    p.exists_toNativeTrajectory_of_causalMatch hm M hw hV hM
  let T := p.toNativeTrajectory hm c
  have hTk : T.compensated = p.kernel hw := hComp.trans hV
  obtain ⟨t, coords, hHistReal, hForward, hInitial, hHist, _, _, _, _, hSampled⟩ := hM
  have hHistory : T.history = sourceCriticalHistoryOfCoordinates t coords := hH.trans hHist
  have hFields (j : ℕ) : 0 < T.normalization.Z j :=
    (congrFun hZ j).symm ▸ M.referenceNormalization_pos j
  have hRatio (j : ℕ) :
      |T.normalization.z j| < (1 : ℝ)/96 := by
    cases j with
    | zero => rw [T.normalization.z_zero, abs_zero]; norm_num
    | succ j =>
      have hRecurrence :
          M.referenceNormalization (j + 1) =
            M.referenceNormalization j * (1 + T.normalization.z (j + 1)) := by
        calc
          _ = T.normalization.Z (j + 1) := (congrFun hZ _).symm
          _ = T.normalization.Z j * (1 + T.normalization.z (j + 1)) :=
            (T.normalization.step j).2
          _ = _ := congrArg (fun z => z * (1 + T.normalization.z (j + 1))) (congrFun hZ j)
      have hEq :
          M.referenceNormalization (j + 1) / M.referenceNormalization j - 1 =
            T.normalization.z (j + 1) := by
        rw [hRecurrence, mul_comm, mul_div_cancel_right₀ _ (M.referenceNormalization_pos j).ne']
        ring
      exact (hEq ▸ hBounds.2.2.2 j).trans_lt hSmall
  have hScalar' (j : ℕ) :
      criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) j =
        (T.normalization.z j : ℂ) := by
    unfold Packet8NativeTrajectoryAt.normalization
    rw [hH]
    exact hScalar j
  refine ⟨c, ⟨?_, hTk.symm ▸ hReal, hHistory.symm ▸ hHistReal, ?_, ?_, ?_, hFields, ?_⟩,
    hComp, hH, hZ, hShell, hPresc⟩
  · let d := coefficientRgMovingScale S.Cd S.cd β
    have hd : 0 ≤ d := (mul_pos S.Cd.property (Real.exp_pos _)).le
    have hn : physicalChartParameterNorm p.y.val ≤ 3 * ‖p.y.val‖ := by
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p.y.val) 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_fst_le p.y.val.2).trans (norm_snd_le p.y.val)) 2
      have h₃ := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_snd_le p.y.val.2).trans (norm_snd_le p.y.val)) 2
      unfold physicalChartParameterNorm
      exact (Real.sqrt_le_left (by positivity)).2
        (by nlinarith only [h₁, h₂, h₃, sq_nonneg ‖p.y.val‖])
    refine ⟨3 * S.Y + 1, by positivity [S.yNonneg], ?_⟩
    calc
      _ ≤ 3 * ‖p.y.val‖ := hn
      _ ≤ 3 * (S.Y * d) := mul_le_mul_of_nonneg_left p.tuned (by norm_num)
      _ ≤ (3 * S.Y + 1) * d := by nlinarith only [hd]
  · rw [hHistory, hComp]
    exact hForward
  · unfold Packet8NativeTrajectoryAt.initialReadout Packet8NativeTrajectoryAt.normalization
    rw [hHistory, hComp]
    exact hInitial
  · refine ⟨1/96, by norm_num, fun j => ?_⟩
    let z := criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) j
    change z = (T.normalization.z j : ℂ) ∧ ‖z‖ < 1/96 ∧ ‖z‖ < 1/96 ∧ 1 + z ≠ 0
    have hz : z = (T.normalization.z j : ℂ) := hScalar' j
    have hj := hRatio j
    have hnorm : ‖z‖ < 1/96 := by rw [hz, Complex.norm_real, Real.norm_eq_abs]; exact hj
    refine ⟨hz, hnorm, hnorm, ?_⟩
    have hPos : 0 < 1 + T.normalization.z j := by linarith only [(abs_lt.mp hj).1]
    rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hPos.ne'
  · intro j
    change Quotient.mk (sourceRGActionSetoid D j)
      (PhysicalT2BulkHistory.normalized A T.compensated j) =
      coefficientRgSampledIntegratedAction D T.shells T.prescription T.compensated j
    calc
      _ = Quotient.mk (sourceRGActionSetoid D j)
          (PhysicalT2BulkHistory.normalized A (p.kernel hw) j) :=
        congrArg (fun V => Quotient.mk (sourceRGActionSetoid D j)
          (PhysicalT2BulkHistory.normalized A V j)) hTk
      _ = M.flow.action.action j := hAction j
      _ = _ := by rw [hComp, hShell, hPresc]; exact hSampled j

end TiltedIsing.Impl.RG.Packet3
