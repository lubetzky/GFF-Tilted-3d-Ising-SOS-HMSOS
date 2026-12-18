-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedCommonRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedLocals

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Packet3 Weak51 TiltedIsing.Impl.Transfer
open scoped ENNReal

/-- Causal flow evidence and ordinary bounds for one trajectory, with the
constants shared by the stopped family. -/
def Packet8SelectedCausalFlowCaps {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (C : JetFlowConstants)
    (B M K cPlanar Cp : ℝ) : Prop :=
  let s := infraredScale T.native.shell
  (∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
    flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
    flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
    T.history = flow.flow.history ∧ T.normalization.Z = flow.referenceNormalization) ∧
  (∀ j, s j ≤ 1) ∧
  (∀ j, |T.normalization.z j| ≤ 1 / 192) ∧
  (∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j) ∧
    SourceRGShellBounds T.native j (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells j) ∧
    SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j)) ∧
  (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ cPlanar (T.shells j)) ∧
  (∀ j (l m : JetLeg) (z : ℤ × ℤ),
    ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
      jetKernelOneStepLineWeight C.κ (s j) z ≤
      Cp * (s j) ^ (1 + (l.2.order + m.2.order))) ∧
  (∀ j, (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j).normAt
      C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d) ∧
    (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
      C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d))

/-- Uniform causal-flow and ordinary caps for the picks. -/
def Packet8SelectedCausalFlowCapsAlong {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support) : Prop :=
  ∃ (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
    0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
    50 * Real.sqrt cPlanar ≤ C.ρ ∧
    P188.Along P (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)

namespace P188

/-- The selected flow bound controls the weighted history coordinates and
the bare quartic plus their full history tail. -/
theorem coordinateCap_along_of_uniformFlowBounds
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : Pos}
    (P : Selection F W support) {B : ℝ} (hB : 0 < B)
    (h : Along P (fun d T =>
      ∃ (κ ρ : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        M.UniformBounds B criticalHistoryExponent ∧ M.dBeta ≤ d ∧
          T.history = M.flow.history)) :
    Along P (fun d T => ‖T.coordinates‖ ≤ B * d ∧
      |T.initialReadout.quartic.re| + criticalFlowHistoryDecayConstant * ‖T.coordinates‖ ≤
        (2 + criticalFlowHistoryDecayConstant) * B * d) := by
  unfold Along at h ⊢
  filter_upwards [h] with β hβ
  intro hstart ξ i sites
  let T := run P β hstart ξ i sites
  obtain ⟨κ, ρ, M, hM, hd, hH⟩ := hβ hstart ξ i sites
  have hEntry (k : ℕ) : ‖T.history.q k‖ +
      |T.history.lambda (k + 1) - T.history.lambda k| ≤ B * M.dBeta * criticalTailRatio ^ k := by
    rw [show T.history = M.flow.history from hH]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hM.2.1 k)
  have hNorm : ‖T.coordinates‖ ≤ B * M.dBeta := by
    refine max_le (lp.norm_le_of_forall_le' _ fun k => ?_)
      (max_le (lp.norm_le_of_forall_le' _ fun k => ?_)
        (lp.norm_le_of_forall_le' _ fun k => ?_))
    · have hq := (norm_fst_le (T.history.q k)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hEntry k))
      change ‖criticalTailRatio ^ k • T.coordinates.1 k‖ ≤ _ at hq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at hq
      exact le_of_mul_le_mul_right hq (pow_pos criticalTailRatio_pos k)
    · have hq := (norm_snd_le (T.history.q k)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (hEntry k))
      change ‖criticalTailRatio ^ k • T.coordinates.2.1 k‖ ≤ _ at hq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at hq
      exact le_of_mul_le_mul_right hq (pow_pos criticalTailRatio_pos k)
    · have hq := (le_add_of_nonneg_left (norm_nonneg (T.history.q k))).trans (hEntry k)
      change |criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 (k + 1) -
        criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 k| ≤ _ at hq
      rw [criticalHistoryQuartic_step, criticalHistoryIncrement, abs_mul,
        abs_of_pos (pow_pos criticalTailRatio_pos k), mul_comm] at hq
      exact le_of_mul_le_mul_right hq (pow_pos criticalTailRatio_pos k)
  have h0 : M.flow.history.lambda 0 = T.initialReadout.quartic.re := by
    rw [← show T.history = M.flow.history from hH]
    exact criticalHistoryQuartic_zero _ _
  have htail := hM.2.1 0
  rw [pow_zero, mul_one] at htail
  have hdiff : |M.flow.history.lambda 0 - M.flow.lambdaLimit| ≤ B * M.dBeta :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg (M.flow.history.q 0))
      (abs_nonneg _))).trans htail
  have ht : |T.initialReadout.quartic.re| ≤ 2 * (B * M.dBeta) := by
    rw [← h0, two_mul]
    exact (show |M.flow.history.lambda 0| ≤
        |M.flow.history.lambda 0 - M.flow.lambdaLimit| + |M.flow.lambdaLimit| by
      simpa only [sub_zero] using abs_sub_le (M.flow.history.lambda 0) M.flow.lambdaLimit 0).trans
        (add_le_add hdiff hM.2.2.1)
  have hm := mul_le_mul_of_nonneg_left hd hB.le
  have hc : 0 ≤ criticalFlowHistoryDecayConstant :=
    (inv_pos.mpr (sub_pos.mpr criticalTailRatio_lt_one)).le
  refine ⟨hNorm.trans hm, ?_⟩
  rw [mul_assoc, add_mul]
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
    (mul_le_mul_of_nonneg_left (hNorm.trans hm) hc)

end P188

end TiltedIsing.Impl.RG
