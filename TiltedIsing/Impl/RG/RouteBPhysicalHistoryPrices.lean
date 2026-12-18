-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical

import TiltedIsing.Impl.RG.RouteBLeafAdmissibilityFloor
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import Mathlib.Tactic

/-! # Cold-amplitude prices for the physical Item 5 history -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The matched causal flow controls the actual physical history at the
Item 5 prices. The quadratic coordinates here are in the undivided old
field units, and the outgoing ratio uses the next normalization index. -/
theorem p8YPhysical_historyPrices_of_causalCaps
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ} (hB : 0 ≤ B)
    (hCaps : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) (j : ℕ) :
    let Y := packet8NativeRunYPhysical T
    ‖(Y.history j).1‖ ≤ 2 * B * d ∧
      ‖(Y.history j).2‖ ≤ B * d ^ 2 ∧ ‖Y.outgoing j‖ ≤ B * d ^ 2 := by
  intro Y
  obtain ⟨⟨κ, ρ, O, _, _, hBounds, hd, hHistory, hZ⟩, _, hRatio, _⟩ := hCaps
  have hd₀ := O.dBeta_pos.le
  have hd' := hd₀.trans hd
  have hIn : (Y.history j).2 = (T.normalization.z j : ℂ) := T.nativeState_ratio_eq hT j
  have hOut : Y.outgoing j = (T.normalization.z (j + 1) : ℂ) :=
    (packet8NativeRunY_history_outgoing_eq_normalization T j).2
  have hz (k : ℕ) : |T.normalization.z k| ≤ B * d ^ 2 :=
    (T.scalar_cap_of_matched O hZ hBounds k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hd 2) hB)
  have hUnit : ‖1 + (Y.history j).2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, hIn, Complex.norm_real, Real.norm_eq_abs]
    linarith [hRatio j]
  have hDecay : ((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j ≤ 1 := by
    apply pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    norm_num [criticalHistoryExponent]
  have hEntry := (hBounds.2.1 j).trans
    (mul_le_of_le_one_right (mul_nonneg hB hd₀) hDecay)
  have hEntry' : criticalFlowQuadraticCoefficientNorm (T.history.q j) ≤ B * d ∧
      |T.history.lambda j - O.flow.lambdaLimit| ≤ B * d := by
    rw [hHistory]
    have h := mul_le_mul_of_nonneg_left hd hB
    have hq : 0 ≤ criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) :=
      (norm_nonneg _).trans (le_max_left _ _)
    exact ⟨by linarith [abs_nonneg (O.flow.history.lambda (j+1) - O.flow.history.lambda j),
        abs_nonneg (O.flow.history.lambda j - O.flow.lambdaLimit)],
      by linarith [abs_nonneg (O.flow.history.lambda (j+1) - O.flow.history.lambda j)]⟩
  have hQ₁ : ‖(T.history.q j).1‖ ≤ B * d := (le_max_left _ _).trans hEntry'.1
  have hQ₂ : ‖(T.history.q j).2‖ ≤ B * d := (le_max_right _ _).trans hEntry'.1
  obtain ⟨hConst, hSlope⟩ := p8YPhysical_quadratics_of_isMatched T hT j
  have hBd : 0 ≤ 2 * B * d := mul_nonneg (mul_nonneg (by norm_num) hB) hd'
  have hConst' : ‖(Y.history j).1.1‖ ≤ 2 * B * d := by
    apply (pi_norm_le_iff_of_nonneg hBd).2
    intro v
    rw [hConst, norm_div, norm_mul]
    have h := mul_le_mul hUnit ((norm_le_pi_norm _ v).trans hQ₁) (norm_nonneg _) (by norm_num)
    norm_num at ⊢
    linarith
  have hSlope' : ‖(Y.history j).1.2.1‖ ≤ 2 * B * d := by
    apply (pi_norm_le_iff_of_nonneg hBd).2
    intro v
    apply (pi_norm_le_iff_of_nonneg hBd).2
    intro a
    rw [hSlope, norm_mul]
    simpa only [mul_assoc] using
      mul_le_mul hUnit ((norm_le_pi_norm _ (v, a)).trans hQ₂) (norm_nonneg _) (by norm_num)
  have hQuartic : ‖(Y.history j).1.2.2‖ ≤ 2 * B * d := by
    rw [packet8NativeRunYPhysical_history_quartic T hT j, Complex.norm_real, Real.norm_eq_abs]
    have hTail := abs_add_le (T.history.lambda j - O.flow.lambdaLimit) O.flow.lambdaLimit
    rw [sub_add_cancel] at hTail
    linarith [hEntry'.2, hBounds.2.2.1, mul_le_mul_of_nonneg_left hd hB]
  exact ⟨max_le hConst' (max_le hSlope' hQuartic),
    by simpa only [hIn, Complex.norm_real, Real.norm_eq_abs] using hz j,
    by simpa only [hOut, Complex.norm_real, Real.norm_eq_abs] using hz (j+1)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
