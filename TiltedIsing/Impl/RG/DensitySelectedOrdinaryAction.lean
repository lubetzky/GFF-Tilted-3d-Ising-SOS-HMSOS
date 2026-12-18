-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedOrdinaryFiniteness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedZeroInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2FirstAction
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- The prescribed and physical incoming ordinary kernels give the same
action on a member whose selected ordinary norm obeys the cold bound. -/
theorem Packet8SelectedCausalFlowCaps.ordinaryActionAt
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {T : Packet8NativeTrajectoryAt hb hx w d} {C : JetFlowConstants}
    {B M K cPlanar Cp : ℝ}
    (hT : T.IsMatched) (h : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hMd : 0 ≤ M * d) (hSmall : C.c₁ / C.cΓ * (M * d) ≤ 1) (j : ℕ) :
    (sourceRGActionSetoid T.native j).r
      (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) := by
  obtain ⟨_, _, hRatio, hShell, _, _, hOrd⟩ := h
  have hV : T.compensated.FiniteAt C.κ C.ρ (infraredScale T.native.shell 0) := by
    have hInit : PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated 0 =
        T.compensated := physicalT2_firstInput _ _ _
    exact (hInit ▸ (hOrd 0).1).trans_lt ENNReal.ofReal_lt_top
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨hK, hL, hTK, hTL⟩ :=
    T.nativeOrdinaryFiniteness_of_stoppedInputBounds hT C j hV
      (fun k _ => ⟨(hShell k).2.2, hRatio (k + 1)⟩)
      (fun k _ => ⟨M * d, hMd, hSmall, hOrd k⟩) j le_rfl
  cases j with
  | zero => exact T.nativeState_input_action_eq_prescription_zero_of_finiteAt hT C.κ_pos hρ hV hTK
  | succ j =>
    exact T.nativeState_input_action_eq_prescription_succ_of_finiteAt hT j C.κ_pos hρ hK hL hTK hTL

/-- Retain the causal output on the same stopped family and at the same
weights as the two ordinary actions. The cold reserves hold uniformly. -/
theorem Packet8SelectedCausalFlowCapsAlong.ordinaryActionWithCausalFlow
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support} (h : Packet8SelectedCausalFlowCapsAlong P) :
    ∃ (C : JetFlowConstants) (cPlanar B M : ℝ), 0 < cPlanar ∧ 0 < B ∧ 0 < M ∧
      Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 ∧
      50 * Real.sqrt cPlanar ≤ C.ρ ∧
      P188.Along P (fun d T =>
        let D := T.native
        let s := infraredScale D.shell
        let input := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
        let bulk := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
        T.IsMatched ∧ d ≤ 1 ∧ B * d ^ 2 ≤ 1 / 32 ∧ C.c₁ / cPlanar * (M * d) < 1 / 2 ∧
        (∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
          O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧
          O.UniformBounds B criticalHistoryExponent ∧ O.dBeta ≤ d ∧
          T.history = O.flow.history) ∧
        ∀ j {κ : ℝ}, 0 ≤ κ → κ ≤ C.κ →
          s j ≤ 1 ∧ SourceRGShellBounds D j κ C.c₁ cPlanar (T.shells j) ∧
          (input j).FiniteAt κ C.ρ (s j) ∧ (bulk j).FiniteAt κ C.ρ (s j) ∧
          C.c₁ / cPlanar * ((input j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
          C.c₁ / cPlanar * ((bulk j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
          ‖(T.prescription.normalization j)⁻¹‖ ≤ 17 / 16 ∧
          (sourceRGActionSetoid D j).r (input j) (bulk j) ∧
          ((bulk j).normAt κ C.ρ (s j)).toReal ≤ M * d) := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, _, hPlanar, _, hDegree, hAlong⟩ := h
  let b β := coefficientRgMovingScale P.B.val P.q.val β
  have hb : Tendsto b atTop (nhds 0) :=
    firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property
  have hSmall : ∀ᶠ β : ℝ in atTop, C.c₁ / C.cΓ * (M * b β) ≤ 1 := by
    have h := (tendsto_const_nhds (x := C.c₁ / C.cΓ * M)).mul hb
    rw [mul_zero] at h
    simpa only [mul_assoc] using h.eventually_le_const zero_lt_one
  have hSmallPlanar : ∀ᶠ β : ℝ in atTop, C.c₁ / cPlanar * (M * b β) < 1 / 2 := by
    have h := (tendsto_const_nhds (x := C.c₁ / cPlanar * M)).mul hb
    rw [mul_zero] at h
    simpa only [mul_assoc] using h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 := by
    have h := (div_le_iff₀ hρ).mpr
      (show Real.sqrt cPlanar ≤ (1 / 50 : ℝ) * C.ρ from by linarith only [hDegree])
    have hSqrt : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [h, hSqrt]
  have hb₂ : Tendsto (fun β => B * (b β) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hb.pow 2).const_mul B
  refine ⟨C, cPlanar, B, M, hPlanar, hB, hM, hReserve, hDegree, ?_⟩
  filter_upwards [hAlong, hSmall, hSmallPlanar, hb.eventually_le_const zero_lt_one,
    hb₂.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32)] with β hAt hSmall hSmallPlanar hCold hCold₂
  intro hstart ξ i sites
  let T := P188.run P β hstart ξ i sites
  obtain ⟨hMatched, hCaps⟩ := hAt hstart ξ i sites
  have hOrdinary := hCaps
  obtain ⟨hFlow, hScale, hRatio, _, hPlanarShell, _, hOrd⟩ := hOrdinary
  have hb₀ : 0 ≤ M * b β := mul_nonneg hM.le
    (mul_nonneg P.B.property.le (Real.exp_pos _).le)
  intro D s input bulk
  refine ⟨hMatched, hCold, hCold₂, hSmallPlanar, ?_, ?_⟩
  · obtain ⟨κ, ρ, O, hEndpoint, hCausal, hUniform, hd, hHistory, _⟩ := hFlow
    exact ⟨κ, ρ, O, hEndpoint, hCausal, hUniform, hd, hHistory⟩
  intro j κ hκ hκC
  have hNorm (N : ℝ≥0∞) (hN : N ≤ ENNReal.ofReal (M * b β)) :
      C.c₁ / cPlanar * N.toReal ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
    rw [ENNReal.toReal_ofReal hb₀] at h
    exact (mul_le_mul_of_nonneg_left h (div_nonneg C.c₁_pos.le hPlanar.le)).trans hSmallPlanar.le
  have hLower : (99 / 100 : ℝ) ≤ ‖T.prescription.normalization j‖ :=
    T.prescription_normalization_ge (fun k => (hRatio k).trans (by norm_num)) j
  have hZ : ‖(T.prescription.normalization j)⁻¹‖ ≤ 17 / 16 := by
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
    linarith only [hLower]
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hKcap := ((input j).normAt_le_of_spatialWeight_le (ρ := C.ρ) hs.le hκC).trans (hOrd j).1
  have hLcap := ((bulk j).normAt_le_of_spatialWeight_le (ρ := C.ρ) hs.le hκC).trans (hOrd j).2
  refine ⟨hScale j, lastMode_sourceShellBounds_weakenWeight hκ hκC (hPlanarShell j),
    hKcap.trans_lt ENNReal.ofReal_lt_top, hLcap.trans_lt ENNReal.ofReal_lt_top,
    hNorm _ hKcap, hNorm _ hLcap, hZ, Packet8SelectedCausalFlowCaps.ordinaryActionAt hMatched hCaps hb₀ hSmall j, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLcap).trans_eq (ENNReal.toReal_ofReal hb₀)

/-- On the selected run, both finite ordinary inputs give the same adapted
action at every incoming shell. The cold bound is uniform in depth. -/
theorem Packet8SelectedCausalFlowCapsAlong.ordinaryAction
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support} (h : Packet8SelectedCausalFlowCapsAlong P) :
    ∃ (C : JetFlowConstants) (cPlanar : ℝ), 0 < cPlanar ∧
      Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 ∧
      50 * Real.sqrt cPlanar ≤ C.ρ ∧
      P188.Along P (fun _ T =>
        let D := T.native
        let s := infraredScale D.shell
        let input := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
        let bulk := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
        ∀ j {κ : ℝ}, 0 ≤ κ → κ ≤ C.κ →
          s j ≤ 1 ∧ SourceRGShellBounds D j κ C.c₁ cPlanar (T.shells j) ∧
          (input j).FiniteAt κ C.ρ (s j) ∧ (bulk j).FiniteAt κ C.ρ (s j) ∧
          C.c₁ / cPlanar * ((input j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
          C.c₁ / cPlanar * ((bulk j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
          ‖(T.prescription.normalization j)⁻¹‖ ≤ 17 / 16 ∧
          (sourceRGActionSetoid D j).r (input j) (bulk j)) := by
  obtain ⟨C, cPlanar, _, _, hPlanar, _, _, hReserve, hDegree, hAlong⟩ :=
    h.ordinaryActionWithCausalFlow
  refine ⟨C, cPlanar, hPlanar, hReserve, hDegree, ?_⟩
  filter_upwards [hAlong] with β hAt
  intro hstart ξ i sites D s input bulk j κ hκ hκC
  obtain ⟨_, _, _, _, _, hOrd⟩ := hAt hstart ξ i sites
  obtain ⟨hScale, hShell, hInput, hBulk, hInputSmall, hBulkSmall, hDiv, hAction, _⟩ :=
    hOrd j hκ hκC
  exact ⟨hScale, hShell, hInput, hBulk, hInputSmall, hBulkSmall, hDiv, hAction⟩

end TiltedIsing.Impl.RG
