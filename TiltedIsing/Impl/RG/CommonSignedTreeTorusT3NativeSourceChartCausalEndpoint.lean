-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedHistoryUniqueness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartForwardForcing
import TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap

/-! # Ordinary history bounds from a certified causal endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The shell-zero jet fixes the forward history and the reference
normalization on a common compensated endpoint. No small-ball uniqueness
is needed for identification on that endpoint. -/
theorem history_normalization_eq_of_causalEndpoint
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hCausal : M.FlowIsCausal) (hEndpoint : M.initialInteraction = T.compensated) :
    T.history = M.flow.history ∧ T.normalization.Z = M.referenceNormalization := by
  obtain ⟨t, x, _, hForward, hInitial, hHistory, _, hNormalization, _⟩ := hCausal
  let H := sourceCriticalHistoryOfCoordinates t x
  have hStep : SourceCriticalForwardStep
      (sourceSampledCausalCriticalBeta T.native T.compensated) H := by
    rw [hEndpoint] at hForward
    exact hForward
  have hJet : T.initialReadout =
      (sourceCriticalPrescribedHistory H (fun _ => 1)).localCoefficients 0 := by
    rw [hEndpoint] at hInitial
    exact hInitial
  have hSame := T.history_eq_of_forward_and_initialReadout hT H hStep hJet
  refine ⟨hSame.trans hHistory.symm, ?_⟩
  unfold Packet8NativeTrajectoryAt.normalization
  rw [hSame]
  exact hNormalization.symm

/-- The uniform bounds of a causal output on the literal compensated
endpoint bound the ratios and local jets of the supplied matched history. -/
theorem prescription_caps_of_causalEndpoint
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ C r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hCausal : M.FlowIsCausal) (hEndpoint : M.initialInteraction = T.compensated)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hM : M.UniformBounds C r) (j : ℕ) :
    ‖T.prescription.normalization j - 1‖ ≤ C * M.dBeta ^ 2 ∧
      (T.prescription.localCoefficients j).magnitude ≤ 2 * C * M.dBeta := by
  obtain ⟨hHistory, hNormalization⟩ :=
    T.history_normalization_eq_of_causalEndpoint hT M hCausal hEndpoint
  exact T.prescription_caps_of_matched M hHistory hNormalization hC hr hM j

/-- A certified decay rate at least as large as the history exponent
gives a uniform bound on the actual weighted forcing, via the forward
identities for the supplied history. -/
theorem sampledForcing_weighted_norm_le_of_causalEndpoint
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ C r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hCausal : M.FlowIsCausal) (hEndpoint : M.initialInteraction = T.compensated)
    (hC : 0 ≤ C) (hr : criticalHistoryExponent ≤ r) (hM : M.UniformBounds C r) (j : ℕ) :
    criticalFlowHistoryWeight j *
      ‖jetFlowLocalEncode (sourceSampledCausalCriticalBeta T.native T.compensated T.history j)‖ ≤
        (2 + criticalTailRatio) * (C * M.dBeta) := by
  obtain ⟨hHistory, _⟩ := T.history_normalization_eq_of_causalEndpoint hT M hCausal hEndpoint
  have hDecay (k : ℕ) : ((2 : ℝ) ^ (-r)) ^ k ≤ criticalTailRatio ^ k := by
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hr)
  have hEntry (k : ℕ) : ‖T.history.q k‖ +
      |T.history.lambda (k + 1) - T.history.lambda k| ≤ C * M.dBeta * criticalTailRatio ^ k := by
    rw [hHistory]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hM.2.1 k)).trans
      (mul_le_mul_of_nonneg_left (hDecay k) (mul_nonneg hC M.dBeta_pos.le))
  have hNorm : ‖T.coordinates‖ ≤ C * M.dBeta := by
    refine max_le (lp.norm_le_of_forall_le' _ fun k => ?_)
      (max_le (lp.norm_le_of_forall_le' _ fun k => ?_)
        (lp.norm_le_of_forall_le' _ fun k => ?_))
    · have h := (norm_fst_le (T.history.q k)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hEntry k))
      change ‖criticalTailRatio ^ k • T.coordinates.1 k‖ ≤ _ at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at h
      exact le_of_mul_le_mul_right h (pow_pos criticalTailRatio_pos k)
    · have h := (norm_snd_le (T.history.q k)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hEntry k))
      change ‖criticalTailRatio ^ k • T.coordinates.2.1 k‖ ≤ _ at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at h
      exact le_of_mul_le_mul_right h (pow_pos criticalTailRatio_pos k)
    · have h := (le_add_of_nonneg_left (norm_nonneg (T.history.q k))).trans (hEntry k)
      change |criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 (k + 1) -
        criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 k| ≤ _ at h
      rw [criticalHistoryQuartic_step, criticalHistoryIncrement, abs_mul,
        abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at h
      exact le_of_mul_le_mul_right h (pow_pos criticalTailRatio_pos k)
  exact (T.sampledForcing_weighted_norm_le_of_forward hT j).trans
    (mul_le_mul_of_nonneg_left hNorm (by positivity [criticalTailRatio_pos]))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
