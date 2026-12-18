-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
public import TiltedIsing.Impl.Reference.GMT17NativeTopMoment
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # The first generated ratio on a common coupling interval

The pinned spatial bound controls the sine moment of the actual
connected expansion. Its sum is linear in the small bare coupling
with no dependence on the period. The resulting ratio can be used on
any prescribed positive compact subdisc of the next dressed line.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster Filter
open scoped ENNReal

/-- The sine jet of each positive connected order of the actual native
top shell is dominated by a geometric series, uniformly in the period. -/
theorem topRatio_order_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k : ℕ,
      ‖ratio n (nativeLogCoefficient n 0 (barePotential n v) (k + 1))‖ ≤
        B * |v| * (1 / 2 : ℝ) ^ k := by
  obtain ⟨B, r, hB, hr, h⟩ := topChargedLog_order_moment_bound
  refine ⟨8 * B, r, by positivity, hr, fun n v hv k => ?_⟩
  rw [nativeLogCoefficient_eq_charged, ratio_bare, preparedPotential_bare_eq]
  have hb := ratio_charged_le_pinned_moment n
    (siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
      (nativeChargedInput n (barePotential n v)) (k + 1))
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hb.trans ?_)
  refine (mul_le_mul' le_rfl (h n v hv k (chargedExternalLeg n (0, 0)))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  congr 1
  ring

/-- On one interval around zero, the top vacuum is eventually nonzero
and the first generated ratio lies in the specified compact subdisc. -/
theorem topVacuum_and_firstRatio {ρ : ℝ} (hρ₀ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 ∧
      ‖ratio n (finitePotential n v 1)‖ ≤ ρ := by
  obtain ⟨B, r₁, hB, hr₁, horder⟩ := topRatio_order_bound
  obtain ⟨r₀, hr₀, hvac⟩ := topVacuum_ne
  let r := min (min r₀ r₁) (ρ / (2 * B + 1))
  have hBpos : 0 < 2 * B + 1 := by positivity
  refine ⟨r, lt_min (lt_min hr₀ hr₁) (div_pos hρ₀ hBpos), ?_⟩
  intro v hv
  have hv₀ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv₁ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  filter_upwards [hvac v hv₀] with n hn
  refine ⟨hn.2, ?_⟩
  have hread := congrArg Prod.snd
    (connectedStep_readouts_of_summable n 0 (barePotential n v)
      (barePotential_lowCoord n v ∅ (by simp)) hn.1)
  change ratio n (connectedStep n 0 (barePotential n v)) =
    ∑' k, ratio n (nativeLogCoefficient n 0 (barePotential n v) k) at hread
  change ‖ratio n (connectedStep n 0 (barePotential n v))‖ ≤ ρ
  rw [hread]
  let f k := ratio n (nativeLogCoefficient n 0 (barePotential n v) k)
  let M k := B * |v| * (1 / 2 : ℝ) ^ k
  have hsumM : Summable M :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  have hsumF : Summable fun k => ‖f (k + 1)‖ :=
    hsumM.of_nonneg_of_le (fun _ => norm_nonneg _) (horder n v hv₁)
  have hf₀ : f 0 = 0 := by
    dsimp only [f]
    rw [show nativeLogCoefficient n 0 (barePotential n v) 0 = 0 by
      simp [nativeLogCoefficient, firstSourceOrdinaryLogCoefficient], ← ratioLinear_apply, map_zero]
  change ‖∑' k, f k‖ ≤ ρ
  rw [tsum_eq_zero_add' hsumF.of_norm, hf₀, zero_add]
  calc
    _ ≤ ∑' k, ‖f (k + 1)‖ := norm_tsum_le_tsum_norm hsumF
    _ ≤ ∑' k, M k := hsumF.tsum_le_tsum (horder n v hv₁) hsumM
    _ = (2 * B) * |v| := by
      dsimp only [M]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring
    _ ≤ ρ := by
      have hsmall := (lt_div_iff₀ hBpos).mp (hv.trans_le (min_le_right _ _))
      rw [mul_comm]
      exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg v)).trans hsmall.le)

end TiltedIsing.Impl.Reference.GMT17Native
