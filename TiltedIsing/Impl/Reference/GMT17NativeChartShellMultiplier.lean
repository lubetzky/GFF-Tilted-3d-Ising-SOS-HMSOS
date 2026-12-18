-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartCausalLine
public import TiltedIsing.Impl.Reference.GMT17NativeChartDisplacement
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import Mathlib.Tactic

/-! # The folded old-unit shell multiplier

The positive-depth line keeps the sublattice phase and the half of
(6.43). Its rescaled support and mass use constants independent of
the depth and of the incoming ratio on the half-disc.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- The multiplier before the incoming field normalization of (6.46). -/
noncomputable def chartOldUnitMultiplier (j : ℕ) (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  chartCellMultiplier j z w q * (1 + z)⁻¹

/-- A common radius for the scale-one support and the displacement estimate. -/
noncomputable def chartInnerLineRadius (D : InfraredShellData) : ℝ :=
  max 1 (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val)

theorem chartInnerLineRadius_pos (D : InfraredShellData) : 0 < chartInnerLineRadius D :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The folded old-unit multiplier is smooth on the momentum plane. -/
theorem chartOldUnitMultiplier_contDiff (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : Fin 2) :
    ContDiff ℝ ∞ (chartOldUnitMultiplier j z w) := by
  have hp : ContDiff ℝ ∞ (fun q => -chartCellMomentum q) := by
    unfold chartCellMomentum
    fun_prop
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Complex.exp ((p.1 : ℂ) * Complex.I)) := by
    exact ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact ((he.comp hp).mul ((covarianceLift_contDiff j hz (chartFirstMajorana w)).comp hp)).mul contDiff_const

/-- The support in engineering-scale coordinates fits one fixed ball. -/
theorem chartOldUnitMultiplier_rescaled_support (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (z : ℂ) (w : Fin 2) :
    Function.support (shellRescaledMultiplier (chartOldUnitMultiplier j z w)
      (infraredScale D j)) ⊆ Metric.closedBall 0 (chartInnerLineRadius D) := by
  intro q hq
  let s := infraredScale D j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hA : chartCellMultiplier j z w (s • q) ≠ 0 := by
    intro hzero
    exact hq (by simp [shellRescaledMultiplier, s, chartOldUnitMultiplier, hzero])
  have h := chartCellMultiplier_inner_radius_of_ne_zero D hj z w hA
  have hq' : ‖s • q‖ ≤ momentumNorm (s • q) := momentumProductNorm_le _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hq'
  change momentumNorm (s • q) ≤ _ * s at h
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_comm s (chartInnerLineRadius D)]
  exact (hq'.trans h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)

/-- One bound for the rescaled multiplier on the whole folded shell. -/
theorem chartOldUnitMultiplier_rescaled_norm_le (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (w : Fin 2) (q : ℝ × ℝ) :
    ‖shellRescaledMultiplier (chartOldUnitMultiplier j z w) (infraredScale D j) q‖ ≤
      3 * D.dStar.val := by
  let s := infraredScale D j
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  rw [shellRescaledMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ s * (3 * (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left (chartCellMultiplier_oldUnits_norm_le hj hz w _) hs.le
    _ = _ := by
      dsimp [s, infraredScale]
      field_simp

/-- The integral needed for the folded Gram vectors is (O(s)), with
one explicit constant for every positive shell and admissible ratio. -/
theorem chartOldUnitMultiplier_mass_le (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (w : Fin 2) :
    (∫ q, ‖chartOldUnitMultiplier j z w q‖) ≤
      (3 * D.dStar.val * (volume (Metric.closedBall (0 : ℝ × ℝ)
        (chartInnerLineRadius D))).toReal) * infraredScale D j := by
  let s := infraredScale D j
  let G := chartOldUnitMultiplier j z w
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hsm := chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w
  rw [shellRescaledMultiplier_integral_norm G s hs]
  have h := infraredDirectionalJet_integral_le (shellRescaledMultiplier_contDiff hsm s)
    (1, 0) 0 (isCompact_closedBall (0 : ℝ × ℝ) (chartInnerLineRadius D))
    (chartOldUnitMultiplier_rescaled_support D hj z w) (3 * D.dStar.val)
    (mul_nonneg (by norm_num) D.dStar.property.le)
    (chartOldUnitMultiplier_rescaled_norm_le D hj hz w)
  rw [mul_comm _ s]
  exact mul_le_mul_of_nonneg_left h hs.le

end TiltedIsing.Impl.Reference.GMT17Native
