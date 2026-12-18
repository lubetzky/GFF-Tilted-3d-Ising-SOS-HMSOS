-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51

/-- Price the sourced prefix at an ordinary ceiling already fixed in the
ordinary comparison. The cold threshold controls the winding error at that
ceiling uniformly over all source supports. -/
theorem s8Stopped_comparisonPrices_of_fixedOrdinaryCeiling
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {L Λ factor sMax b Aord Aerr bulkMax d₀ ε Lp Bprefix : ℝ}
    (hΛ : 0 ≤ Λ) (hΛL : Λ ≤ L) (hFactor : 0 ≤ factor)
    (hb : 0 < b) (hbL : L * b ≤ 1 / 8)
    (hBulk : 0 < bulkMax) (hd₀ : 0 < d₀) (hε : 0 < ε) (hBprefix : 0 ≤ Bprefix) :
    let k := max 1 (2 * Λ * bulkMax + Lp) * Bprefix
    ∃ M error : ℝ, 0 < M ∧ M ≤ ε ∧ error = M * k ∧ 0 ≤ error ∧
      2 * (M + error) < Real.pi ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ sMax →
        Λ * b + factor * s ^ 2 * M ≤ 1 ∧
        L * (2 * b) + L * s ^ 2 * (M + error) ≤ 1 / 2) ∧
      ∀ᶠ β : ℝ in atTop,
        let d := coefficientRgMovingScale S.Cd S.cd β
        0 ≤ d ∧ d ≤ d₀ ∧ Aord * d ≤ b ∧ Aerr * d ≤ min b bulkMax := by
  intro k
  have hL := hΛ.trans hΛL
  have hk : 0 ≤ k := mul_nonneg (zero_le_one.trans (le_max_left ..)) hBprefix
  let D := (L * sMax ^ 2 + factor * sMax ^ 2 + 1) * (1 + k)
  have hD : 0 < D := by dsimp only [D]; positivity
  let M := min ε ((1 / 4 : ℝ) / D)
  have hM : 0 < M := lt_min hε (div_pos (by norm_num) hD)
  have hDM : D * M ≤ 1 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right ..)
  let error := M * k
  have hError : 0 ≤ error := mul_nonneg hM.le hk
  have hTotal : (L * sMax ^ 2 + factor * sMax ^ 2 + 1) * (M + error) ≤ 1 / 4 := by
    convert hDM using 1
    dsimp only [D, error]
    ring
  have hArea : M + error ≤ 1 / 4 := calc
    _ = 1 * (M + error) := (one_mul _).symm
    _ ≤ (L * sMax ^ 2 + factor * sMax ^ 2 + 1) * (M + error) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    _ ≤ _ := hTotal
  refine ⟨M, error, hM, min_le_left .., rfl, hError,
    by linarith only [hArea, Real.pi_gt_three], ?_, ?_⟩
  · intro s hs hsMax
    have hs₂ := pow_le_pow_left₀ hs hsMax 2
    have hFactorTotal : factor * s ^ 2 * M ≤ 1 / 4 := calc
      _ ≤ factor * sMax ^ 2 * (M + error) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs₂ hFactor)
          (le_add_of_nonneg_right hError) hM.le (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hL (sq_nonneg sMax)])
        (add_nonneg hM.le hError)).trans hTotal
    have hSourced : L * s ^ 2 * (M + error) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hs₂ hL).trans (by linarith only [mul_nonneg hFactor (sq_nonneg sMax)]))
        (add_nonneg hM.le hError)).trans hTotal
    have hOrd := (mul_le_mul_of_nonneg_right hΛL hb.le).trans hbL
    exact ⟨by linarith only [hOrd, hFactorTotal], by linarith only [hbL, hSourced]⟩
  · have hd : Tendsto (coefficientRgMovingScale S.Cd S.cd) atTop (nhds 0) :=
      firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property
    have hOrd : Tendsto (fun β => Aord * coefficientRgMovingScale S.Cd S.cd β) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Aord)).mul hd
    have hErr : Tendsto (fun β => Aerr * coefficientRgMovingScale S.Cd S.cd β) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Aerr)).mul hd
    filter_upwards [hd.eventually_le_const hd₀, hOrd.eventually_le_const hb,
      hErr.eventually_le_const (lt_min hb hBulk)] with β hβ hOrd hErr
    exact ⟨by unfold coefficientRgMovingScale; positivity [S.Cd.property], hβ, hOrd, hErr⟩

end TiltedIsing.Impl.RG.Packet3
