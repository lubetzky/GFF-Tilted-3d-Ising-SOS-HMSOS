-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartDefectLine
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import Mathlib.Tactic

/-! # Changing the incoming ratio in the folded line

This is the separate line change incurred after comparing the two
subtractions at a common incoming ratio. The line is in old field
units on both branches.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell

/-- Changing a prescribed incoming ratio in the half-disc multiplies
the old-unit line by an exact signed resolvent factor. -/
theorem chartCellMultiplier_oldUnits_sub_eq {j : ℕ}
    {z ζ : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hζ : ‖ζ‖ ≤ 1 / 2) (ω : Fin 2) (q : ℝ × ℝ) :
    let χ := (cutoffLift j (-chartCellMomentum q) : ℂ)
    chartCellMultiplier j z ω q * (1 + z)⁻¹ -
      chartCellMultiplier j ζ ω q * (1 + ζ)⁻¹ =
      (chartCellMultiplier j ζ ω q * (1 + ζ)⁻¹) * ((ζ - z) * χ / (1 + z * χ)) := by
  intro χ
  let p := -chartCellMomentum q
  let d := 2 * dirac (plusChirality (chartFirstMajorana ω)) (sineMomentum p)
  have hzn : 1 + z * χ ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (chartDressing_norm_lower hz j p))
  have hζn : 1 + ζ * χ ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (chartDressing_norm_lower hζ j p))
  let a := Complex.exp ((p.1 : ℂ) * Complex.I) * (shellLift j p : ℂ) * d⁻¹
  have he (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) :
      chartCellMultiplier j u ω q * (1 + u)⁻¹ = a / (1 + u * χ) := by
    rw [chartCellMultiplier_eq]
    change Complex.exp ((p.1 : ℂ) * Complex.I) *
      (((shellLift j p : ℂ) * (1 + u) / (1 + u * χ)) / d) * (1 + u)⁻¹ = _
    simp only [a, div_eq_mul_inv]
    calc
      _ = (Complex.exp ((p.1 : ℂ) * Complex.I) * (shellLift j p : ℂ) * d⁻¹ *
          (1 + u * χ)⁻¹) * ((1 + u) * (1 + u)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (one_add_ne_zero_of_small hu), mul_one]
  rw [he z hz, he ζ hζ]
  rw [div_sub_div _ _ hzn hζn, div_mul_div_comm, mul_comm (1 + z * χ) (1 + ζ * χ)]
  congr 1
  ring

/-- The folded old-unit line is uniformly Lipschitz in the incoming
ratio after removing its engineering factor (2^j). The estimate
applies on the entire shell, including the region where it vanishes. -/
theorem chartCellMultiplier_oldUnits_sub_le {j : ℕ} (hj : 1 ≤ j)
    {z ζ : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hζ : ‖ζ‖ ≤ 1 / 2) (ω : Fin 2) (q : ℝ × ℝ) :
    ‖chartCellMultiplier j z ω q * (1 + z)⁻¹ -
      chartCellMultiplier j ζ ω q * (1 + ζ)⁻¹‖ ≤
      (6 * (2 : ℝ) ^ j) * ‖z - ζ‖ := by
  let p := -chartCellMomentum q
  let χ := (cutoffLift j p : ℂ)
  have hc : ‖χ‖ ≤ 1 := by
    rw [show χ = (cutoffLift j p : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoffLift_range j p).1]
    exact (cutoffLift_range j p).2
  have hd : 1 / 2 ≤ ‖1 + z * χ‖ := chartDressing_norm_lower hz j p
  have hr : ‖(ζ - z) * χ / (1 + z * χ)‖ ≤ 2 * ‖z - ζ‖ := by
    rw [norm_div, norm_mul, norm_sub_rev]
    calc
      _ ≤ ‖z - ζ‖ / (1 / 2) :=
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hc)
          (norm_nonneg _)).trans (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hd)
      _ = _ := by ring
  rw [chartCellMultiplier_oldUnits_sub_eq hz hζ ω q, norm_mul]
  change _ * ‖(ζ - z) * χ / (1 + z * χ)‖ ≤ _
  exact (mul_le_mul (chartCellMultiplier_oldUnits_norm_le hj hζ ω q) hr
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Native
