-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticStarts
public import TiltedIsing.Impl.Reference.GMT17NativeChartDefectLine
import Mathlib.Tactic

/-! # A kinetic insertion against the actual folded line

The ordered native stencil from one physical start produces half of
the relative line insertion. Summing both starts gives the entire
relative insertion. This is a signed multiplier identity on positive
shells and includes the incoming normalization.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17NativeShell

/-- In previous field units the actual folded line multiplies the
one-start native insertion to half of the dressed shell factor. -/
theorem chartCellMultiplier_oldUnits_mul_folded_kinetic {j : ℕ} (hj : 1 ≤ j)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (ω : Fin 2) (q : ℝ × ℝ) :
    let p := -chartCellMomentum q
    chartCellMultiplier j z ω q * (1 + z)⁻¹ * chartCellKineticSymbol ω z q =
      (z / 2) * ((shellLift j p : ℂ) / (1 + z * (cutoffLift j p : ℂ))) := by
  intro p
  let v := chartCellMomentum q
  let d := dirac (plusChirality (chartFirstMajorana ω)) (sineMomentum p)
  let Z := 1 + z * (cutoffLift j p : ℂ)
  have hd :
      d = chartNativeUnit ω 0 * (Real.sin v.1 : ℂ) +
        chartNativeUnit ω 1 * (Real.sin v.2 : ℂ) := by
    fin_cases ω <;> apply Complex.ext <;>
      norm_num [d, p, v, chartNativeUnit, dirac, chartFirstMajorana, plusChirality, sineMomentum,
        Real.sin_neg, Fin.val_castLE, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    all_goals rw [← Complex.ofReal_sin, Complex.ofReal_re]
  have hK : chartCellKineticSymbol ω z q = Complex.exp ((v.1 : ℂ) * Complex.I) * (z * d) := by
    rw [chartCellKineticSymbol_factor, hd]
    change Complex.exp ((v.1 : ℂ) * Complex.I) * _ = _
    ring
  rw [chartCellMultiplier_eq, hK]
  change Complex.exp ((p.1 : ℂ) * Complex.I) *
    (((shellLift j p : ℂ) * (1 + z) / Z) / (2 * d)) * (1 + z)⁻¹ *
    (Complex.exp ((v.1 : ℂ) * Complex.I) * (z * d)) = _
  by_cases hs : shellLift j p = 0
  · simp [hs]
  have hd' : d ≠ 0 := norm_pos_iff.mp
    ((by positivity : 0 < (2 : ℝ)⁻¹ ^ j / 3).trans_le (chartInnerShell_sine_lower hj ω hs))
  have hZ : Z ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (chartDressing_norm_lower hz j p))
  have hph : Complex.exp ((p.1 : ℂ) * Complex.I) * Complex.exp ((v.1 : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul]
    simp [p, v]
  calc
    _ = (Complex.exp ((p.1 : ℂ) * Complex.I) * Complex.exp ((v.1 : ℂ) * Complex.I)) *
        ((((shellLift j p : ℂ) * (1 + z) / Z) / (2 * d)) * (1 + z)⁻¹ * (z * d)) := by ring
    _ = _ := by
      rw [hph, one_mul]
      change _ = (z / 2) * ((shellLift j p : ℂ) / Z)
      field_simp [hd', hZ, one_add_ne_zero_of_small hz]

/-- The full native kinetic insertion gives the expected relative
factor z against the same folded line. Both physical starts are
required for the cancellation of the covariance half. -/
theorem chartCellMultiplier_oldUnits_mul_native_kinetic {j : ℕ} (hj : 1 ≤ j)
    {K : PlaneKernel} (hK : PlaneKineticForm K) (hz : ‖planeRatio K‖ ≤ 1 / 2)
    (ω : Fin 2) (q : ℝ × ℝ) :
    let z := planeRatio K
    let p := -chartCellMomentum q
    chartCellMultiplier j z ω q * (1 + z)⁻¹ * chartNativeKineticBothStarts K ω q =
      z * ((shellLift j p : ℂ) / (1 + z * (cutoffLift j p : ℂ))) := by
  intro z p
  rw [chartNativeKineticBothStarts_eq_twice_folded hK]
  rw [show chartCellMultiplier j z ω q * (1 + z)⁻¹ * (2 * chartCellKineticSymbol ω z q) =
    2 * (chartCellMultiplier j z ω q * (1 + z)⁻¹ * chartCellKineticSymbol ω z q) by ring]
  rw [chartCellMultiplier_oldUnits_mul_folded_kinetic hj hz]
  change 2 * (z / 2 * _) = z * _
  ring

/-- The omitted start gives a nonzero line insertion at a momentum
strictly inside the second band. Its exact normalized multiplier is
z divided by twice the incoming divisor. -/
theorem chartSecondShell_missingStart_line {K : PlaneKernel}
    (hK : PlaneKineticForm K) (hz : ‖planeRatio K‖ ≤ 1 / 2) (ω : Fin 2) :
    let z := planeRatio K
    let q : ℝ × ℝ := (-Real.pi / 6, -Real.pi / 6)
    chartCellMultiplier 1 z ω q * (1 + z)⁻¹ *
      (chartNativeKineticBothStarts K ω q - chartCellKineticSymbol ω z q) =
        z / (2 * (1 + z)) := by
  intro z q
  rw [chartNativeKineticBothStarts_eq_twice_folded hK, two_mul, add_sub_cancel_right]
  rw [chartCellMultiplier_oldUnits_mul_folded_kinetic (by norm_num) hz]
  have hp : -chartCellMomentum q = (Real.pi / 6, 0) := by
    apply Prod.ext <;> dsimp [q, chartCellMomentum] <;> ring
  have hn : momentumNorm (Real.pi / 6, 0) = Real.pi / 6 := by
    simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 6)]
  have h₁ : cutoffLift 1 (Real.pi / 6, 0) = 1 := by
    change theta width ((2 : ℝ) ^ 1 * momentumNorm (Real.pi / 6, 0)) = 1
    rw [hn]
    exact (theta_one_iff width_pos width_le_half_pi (by positivity)).mpr
      (by unfold width; linarith)
  have h₂ : cutoffLift 2 (Real.pi / 6, 0) = 0 := by
    change theta width ((2 : ℝ) ^ 2 * momentumNorm (Real.pi / 6, 0)) = 0
    rw [hn]
    exact theta_zero width_pos width_le_half_pi (by unfold width; norm_num; linarith)
  rw [hp, shellLift, h₁, h₂, sub_zero]
  push_cast
  rw [mul_one]
  change z / 2 * (1 / (1 + z)) = z / (2 * (1 + z))
  rw [div_mul_div_comm, mul_one]

end TiltedIsing.Impl.Reference.GMT17Native
