-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowHistoryCoordinates
import Mathlib.Tactic

/-! # The algebraic part of ball admissibility (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

namespace TiltedIsing.Impl.RG

/-- The initial-value and increment bounds put the entire quartic history
in the smaller polydisc. -/
theorem criticalHistoryQuartic_lt_quarter_of_ball
    (t : ℝ) (m : CriticalBoundedSequence ℝ) {c ε : ℝ}
    (hε : 0 < ε) (hc : (1 + criticalFlowHistoryDecayConstant) * c < 1 / 4)
    (ht : |t| ≤ c * ε) (hm : ‖m‖ ≤ c * ε) (j : ℕ) :
    |criticalHistoryQuartic t m j| < ε / 4 := by
  have hcr : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  calc
    _ ≤ |t| + criticalFlowHistoryDecayConstant * ‖m‖ := criticalHistoryQuartic_abs_le t m j
    _ ≤ c * ε + criticalFlowHistoryDecayConstant * (c * ε) :=
      add_le_add ht (mul_le_mul_of_nonneg_left hm hcr)
    _ = ((1 + criticalFlowHistoryDecayConstant) * c) * ε := by ring
    _ < ε / 4 := by
      have h := mul_lt_mul_of_pos_right hc hε
      linarith

/-- The absorption denominator stays uniformly away from zero once the
quadratic reference jet estimate puts its modulus below one half. -/
theorem criticalAbsorption_denominator_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖1 + z‖ := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  linarith

/-- The reference normalization is positive at every scale, and its
ratio differs from one by the reference scalar jet (§5.4.1 [`sec:infrared-scales`]; Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem criticalReferenceNormalization_ratio_of_jet_bound
    {J : ReferenceNormalizationJet} (R : ReferenceNormalizationRecursion J)
    {b : ℝ} (hb : b < 1) (hz : ∀ j, |R.z (j + 1)| ≤ b) :
    (∀ j, 0 < R.Z j) ∧
      (∀ j, R.Z (j + 1) / R.Z j - 1 = R.z (j + 1)) ∧
      ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  have hpos (j : ℕ) : 0 < R.Z j := by
    induction j with
    | zero => rw [R.Z_zero]; norm_num
    | succ j ih =>
      rw [(R.step j).2]
      exact mul_pos ih (by linarith [neg_abs_le (R.z (j + 1)), hz j])
  have hratio (j : ℕ) : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
    rw [(R.step j).2]
    field_simp [(hpos j).ne']
    <;> ring
  exact ⟨hpos, hratio, fun j => by rw [hratio]; exact hz j⟩

/-- The choices of s₀ and ε in the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] can be made before
the endpoint budget. This is the numerical comparison used once the
two-history estimates are available. -/
theorem criticalTail_thresholds_of_positive_constants
    {c K C : ℝ} (hc : 0 < c) (hK : 0 < K) (hC : 0 < C) :
    ∃ smax > 0, ∃ emax > 0, ∀ s ε δ : ℝ,
      0 ≤ s → s ≤ smax → 0 < ε → ε ≤ emax → 0 ≤ δ → δ ≤ ε ^ 2 →
      K * (C * (δ + ε * (c * ε + s) + ε ^ 2)) ≤ (c * ε) / 2 ∧
      K * (C * (ε + s + δ / ε)) ≤ 1 / 2 := by
  let P := K * C
  have hp : 0 < P := mul_pos hK hC
  refine ⟨min (c / (4 * P)) (1 / (4 * P)), by positivity,
    min (c / (4 * P * (c + 2))) (1 / (8 * P)), by positivity, ?_⟩
  intro s ε δ hs hsmax hε hemax hδ hδmax
  have hs₁ := (le_div_iff₀ (by positivity : 0 < 4 * P)).mp
    (hsmax.trans (min_le_left _ _))
  have hs₂ := (le_div_iff₀ (by positivity : 0 < 4 * P)).mp
    (hsmax.trans (min_le_right _ _))
  have hε₁ := (le_div_iff₀ (by positivity : 0 < 4 * P * (c + 2))).mp
    (hemax.trans (min_le_left _ _))
  have hε₂ := (le_div_iff₀ (by positivity : 0 < 8 * P)).mp
    (hemax.trans (min_le_right _ _))
  have hδ' : δ / ε ≤ ε := (div_le_iff₀ hε).2 (by simpa [pow_two] using hδmax)
  have hδ'' : P * δ ≤ P * ε ^ 2 := mul_le_mul_of_nonneg_left hδmax hp.le
  have hδ''' := mul_le_mul_of_nonneg_left hδ' hp.le
  have hεbound := mul_le_mul_of_nonneg_right
    (show P * (c + 2) * ε + P * s ≤ c / 2 by nlinarith only [hs₁, hε₁]) hε.le
  rw [← mul_assoc, ← mul_assoc]
  change P * (δ + ε * (c * ε + s) + ε ^ 2) ≤ (c * ε) / 2 ∧
    P * (ε + s + δ / ε) ≤ 1 / 2
  constructor
  · nlinarith only [hδ'', hεbound]
  · nlinarith only [hs₂, hε₂, hδ''']

end TiltedIsing.Impl.RG
