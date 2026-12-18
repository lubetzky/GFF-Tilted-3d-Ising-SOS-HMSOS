-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.Reference.Geometric
import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import Mathlib.Tactic

/-! # Ordinary-history marks at the exponent of the short-lag comparison -/

public section

open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

/-- In the input units of the short-lag comparison, both quadratic jets
retain the full matched-history rate `2^{-j/8}`. -/
theorem packet8_shortLag_quadraticDifference_of_uniformFlowBounds
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {κ ρ C : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hC : 0 ≤ C) (hO : O.UniformBounds C criticalHistoryExponent) (hd : O.dBeta ≤ d)
    (hT : T.history = O.flow.history)
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hX : ∀ j, (X.history j).1.1 = 0 ∧ (X.history j).1.2.1 = 0)
    (hz : ∀ j, ‖(Y.history j).2‖ ≤ 1/2)
    (hY : ∀ j,
      (∀ v, (Y.history j).1.1 v = (1 + (Y.history j).2) * (T.history.q j).1 v / 2) ∧
      ∀ v a, (Y.history j).1.2.1 v a = (1 + (Y.history j).2) * (T.history.q j).2 (v, a)) :
    ∀ j, ‖(X.history j).1.1 - (Y.history j).1.1‖ +
        ‖(X.history j).1.2.1 - (Y.history j).1.2.1‖ ≤ (3 * (C * d)) * decay (1/8)^j := by
  intro j
  let Q := criticalFlowQuadraticCoefficientNorm (T.history.q j)
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (le_max_left _ _)
  have hz₁ : ‖(1 : ℂ) + (Y.history j).2‖ ≤ 3/2 := by
    have h := norm_add_le (1 : ℂ) ((Y.history j).2)
    rw [norm_one] at h
    linarith [hz j]
  have hMass : ‖(Y.history j).1.1‖ ≤ (3/2) * Q := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hQ)).mpr
    intro v
    rw [(hY j).1 v, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hq : ‖(T.history.q j).1 v‖ ≤ Q :=
      (norm_le_pi_norm _ _).trans (le_max_left ..)
    have h := mul_le_mul hz₁ hq (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  have hSlope : ‖(Y.history j).1.2.1‖ ≤ (3/2) * Q := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hQ)).mpr
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hQ)).mpr
    intro a
    rw [(hY j).2 v a, norm_mul]
    have hq : ‖(T.history.q j).2 (v, a)‖ ≤ Q :=
      (norm_le_pi_norm _ _).trans (le_max_right ..)
    exact mul_le_mul hz₁ hq (norm_nonneg _) (by norm_num)
  have hBound : Q ≤ C * O.dBeta * criticalTailRatio^j := by
    dsimp only [Q]
    rw [hT]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hO.2.1 j))
  have hB : Q ≤ C * d * decay (1/8)^j := by
    rw [← show criticalTailRatio = decay (1/8) by rfl]
    exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC)
      (pow_nonneg criticalTailRatio_pos.le _))
  rw [(hX j).1, (hX j).2, zero_sub, zero_sub, norm_neg, norm_neg, mul_assoc]
  linarith

/-- The differences in the incoming local jets and both field ratios
keep the one-eighth rate when the incoming ratio is shifted by one shell. -/
theorem packet8_shortLag_historyDifference_of_marks
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {L Q : ℝ} (hL : 0 ≤ L)
    (hX₀ : (X.history 0).2 = 0) (hY₀ : (Y.history 0).2 = 0)
    (hX : ∀ t, (X.history (t + 1)).2 = X.outgoing t)
    (hY : ∀ t, (Y.history (t + 1)).2 = Y.outgoing t)
    (hQuad : ∀ t,
      ‖(X.history t).1.1 - (Y.history t).1.1‖ +
        ‖(X.history t).1.2.1 - (Y.history t).1.2.1‖ ≤ Q * decay (1/8)^t)
    (hMark : ∀ t, ‖(X.history t).1.2.2 - (Y.history t).1.2.2‖ +
      ‖X.outgoing t - Y.outgoing t‖ ≤ L * (2 : ℝ) ^ (-(t : ℝ) / 8)) :
    ∀ t, ‖(X.history t).1 - (Y.history t).1‖ +
      ‖(X.history t).2 - (Y.history t).2‖ + ‖X.outgoing t - Y.outgoing t‖ ≤
        (Q + L + L / decay (1/8)) * decay (1/8)^t := by
  let r := decay (1/8)
  have hr : 0 < r := decay_pos _
  have hm (t : ℕ) :
      ‖(X.history t).1.2.2 - (Y.history t).1.2.2‖ +
        ‖X.outgoing t - Y.outgoing t‖ ≤ L * r^t := by
    simpa only [r, decay_pow, show -(1/8 : ℝ) * t = -(t : ℝ)/8 by ring] using hMark t
  have hIn (t : ℕ) : ‖(X.history t).2 - (Y.history t).2‖ ≤ (L / r) * r^t := by
    cases t with
    | zero => simpa [hX₀, hY₀] using (div_nonneg hL hr.le)
    | succ t =>
      rw [hX, hY]
      have h := (le_add_of_nonneg_left (norm_nonneg
        ((X.history t).1.2.2 - (Y.history t).1.2.2))).trans (hm t)
      convert h using 1
      rw [pow_succ]
      field_simp
  intro t
  have hv : ‖(X.history t).1 - (Y.history t).1‖ ≤
      ‖(X.history t).1.1 - (Y.history t).1.1‖ +
        ‖(X.history t).1.2.1 - (Y.history t).1.2.1‖ +
        ‖(X.history t).1.2.2 - (Y.history t).1.2.2‖ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff]
    constructor
    · linarith [norm_nonneg ((X.history t).1.2.1 - (Y.history t).1.2.1),
        norm_nonneg ((X.history t).1.2.2 - (Y.history t).1.2.2)]
    · constructor <;> linarith [norm_nonneg ((X.history t).1.1 - (Y.history t).1.1),
        norm_nonneg ((X.history t).1.2.1 - (Y.history t).1.2.1),
        norm_nonneg ((X.history t).1.2.2 - (Y.history t).1.2.2)]
  have hq := hQuad t
  have hi := hIn t
  have ht := hm t
  change _ ≤ (Q + L + L / r) * r ^ t
  rw [add_mul, add_mul]
  linarith

end TiltedIsing.Impl.RG.Weak51
