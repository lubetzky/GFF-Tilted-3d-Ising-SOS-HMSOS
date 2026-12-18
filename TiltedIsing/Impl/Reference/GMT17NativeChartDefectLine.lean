-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticGain
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The kinetic defect on a folded inner line

The pointwise product of the actual shell multiplier with the normalized
kinetic discrepancy gains a power of the positive shell radius. This
controls the relative insertion on an internal momentum.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17NativeShell

private theorem chartMomentumNorm_sq (p : ℝ × ℝ) :
    momentumNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem chartAbsCoordinates_le (p : ℝ × ℝ) :
    |p.1| ≤ momentumNorm p ∧ |p.2| ≤ momentumNorm p := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using momentumProductNorm_le p

private theorem chartSineMomentum_lower {p : ℝ × ℝ} (hp : momentumNorm p ≤ Real.pi / 2) :
    (2 / Real.pi) * momentumNorm p ≤ momentumNorm (sineMomentum p) := by
  have h₀ : 0 ≤ 2 / Real.pi := by positivity
  have h₁ := Real.mul_abs_le_abs_sin ((chartAbsCoordinates_le p).1.trans hp)
  have h₂ := Real.mul_abs_le_abs_sin ((chartAbsCoordinates_le p).2.trans hp)
  have hs₁ := pow_le_pow_left₀ (mul_nonneg h₀ (abs_nonneg _)) h₁ 2
  have hs₂ := pow_le_pow_left₀ (mul_nonneg h₀ (abs_nonneg _)) h₂ 2
  simp only [mul_pow, sq_abs] at hs₁ hs₂
  apply (sq_le_sq₀ (mul_nonneg h₀ (momentumNorm_nonneg p)) (momentumNorm_nonneg _)).mp
  rw [mul_pow, chartMomentumNorm_sq, chartMomentumNorm_sq, mul_add]
  exact add_le_add hs₁ hs₂

/-- The physical sine denominator on any positive shell is at least
one third of the dyadic radius, uniformly in chirality. -/
theorem chartInnerShell_sine_lower {j : ℕ} (hj : 1 ≤ j)
    (ω : Fin 2) {p : ℝ × ℝ} (hp : shellLift j p ≠ 0) :
    (2 : ℝ)⁻¹ ^ j / 3 ≤ ‖dirac (plusChirality (chartFirstMajorana ω)) (sineMomentum p)‖ := by
  have hr := chartInnerShell_radius_of_ne_zero hj hp
  have hpow : (2 : ℝ) ≤ 2 ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hhalf : momentumNorm p ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_right hpow (momentumNorm_nonneg p)
    linarith [Real.pi_pos, hr.2]
  rw [dirac_norm]
  refine le_trans ?_ (chartSineMomentum_lower hhalf)
  have hlo : (Real.pi / 6) / (2 : ℝ) ^ j ≤ momentumNorm p :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [hr.1])
  have hh := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 / Real.pi)
  convert hh using 1
  rw [inv_pow]
  field_simp [Real.pi_ne_zero]
  ring

/-- The old-unit dressing divisor is bounded below throughout the
incoming half-disc. -/
theorem chartDressing_norm_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) (p : ℝ × ℝ) :
    1 / 2 ≤ ‖1 + z * (cutoffLift j p : ℂ)‖ := by
  have hχ := cutoffLift_range j p
  have h := norm_sub_le (1 + z * (cutoffLift j p : ℂ)) (z * (cutoffLift j p : ℂ))
  rw [add_sub_cancel_right, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hχ.1] at h
  linarith [mul_le_of_le_one_right (norm_nonneg z) hχ.2]

/-- The prepared line in previous field units, with the incoming
factor cancelled against the normalization of the defect. -/
theorem chartCellMultiplier_oldUnits_norm_le {j : ℕ} (hj : 1 ≤ j)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (ω : Fin 2) (q : ℝ × ℝ) :
    ‖chartCellMultiplier j z ω q * (1 + z)⁻¹‖ ≤ 3 * (2 : ℝ) ^ j := by
  let p := -chartCellMomentum q
  let d := 1 + z * (cutoffLift j p : ℂ)
  let s := dirac (plusChirality (chartFirstMajorana ω)) (sineMomentum p)
  have he : chartCellMultiplier j z ω q * (1 + z)⁻¹ =
      Complex.exp ((p.1 : ℂ) * Complex.I) * ((shellLift j p : ℂ) / (d * (2 * s))) := by
    rw [chartCellMultiplier_eq]
    change Complex.exp ((p.1 : ℂ) * Complex.I) *
      (((shellLift j p : ℂ) * (1 + z) / d) / (2 * s)) * (1 + z)⁻¹ = _
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = Complex.exp ((p.1 : ℂ) * Complex.I) *
          ((shellLift j p : ℂ) * ((2 * s)⁻¹ * d⁻¹)) * ((1 + z) * (1 + z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (one_add_ne_zero_of_small hz), mul_one, mul_inv_rev]
  rw [he, norm_mul, mul_comm (p.1 : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal, one_mul]
  by_cases hp : shellLift j p = 0
  · simp [hp]
  have hχ := cutoffLift_range j p
  have hχ' := cutoffLift_range (j + 1) p
  have ha : |shellLift j p| ≤ 1 := by
    rw [shellLift, abs_le]
    constructor <;> linarith [hχ.1, hχ.2, hχ'.1, hχ'.2]
  have hsin : (2 : ℝ)⁻¹ ^ j / 3 ≤ ‖s‖ := chartInnerShell_sine_lower hj ω hp
  have hd : 1 / 2 ≤ ‖d‖ := chartDressing_norm_lower hz j p
  have hpos : 0 < (2 : ℝ)⁻¹ ^ j / 3 := by positivity
  have hb : (2 : ℝ)⁻¹ ^ j / 3 ≤ ‖d * (2 * s)‖ := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ = (1 / 2 : ℝ) * (2 * ((2 : ℝ)⁻¹ ^ j / 3)) := by ring
      _ ≤ _ := by gcongr
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 1 / ((2 : ℝ)⁻¹ ^ j / 3) :=
      (div_le_div_of_nonneg_right ha (hpos.trans_le hb).le).trans
        (div_le_div_of_nonneg_left zero_le_one hpos hb)
    _ = _ := by rw [inv_pow]; field_simp

/-- On the actual inner line the normalized quadratic defect is
relatively at most (64π²/3)|z|2⁻ʲ, prior to the loop momentum sum. -/
theorem chartCellMultiplier_mul_normalized_defect_le (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (ω : Fin 2) (q : ℝ × ℝ) :
    ‖chartCellMultiplier j z ω q *
      (1 + z)⁻¹ * ((chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
        ((chartCellCandidate D).kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => q))‖ ≤
      (64 * Real.pi ^ 2 / 3) * ‖z‖ * (2 : ℝ)⁻¹ ^ j := by
  let p := -chartCellMomentum q
  by_cases hg : chartCellMultiplier j z ω q = 0
  · rw [hg, zero_mul, zero_mul, norm_zero]
    positivity
  have hsh : shellLift j p ≠ 0 := by
    intro h
    apply hg
    simp [chartCellMultiplier_eq, ← show p = -chartCellMomentum q by rfl, h]
  have hp := (chartInnerShell_radius_of_ne_zero hj hsh).2
  have hq : |q.1| + |q.2| ≤ 2 * momentumNorm p := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (by norm_num) (momentumNorm_nonneg p))).mp
    rw [mul_pow, chartMomentumNorm_sq]
    dsimp [p, chartCellMomentum]
    nlinarith [sq_abs q.1, sq_abs q.2, sq_nonneg (|q.1| - |q.2|)]
  let r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hrid : (2 : ℝ) ^ j * r = 1 := by
    simp [r]
  have hqp : |q.1| + |q.2| ≤ 2 * (2 * Real.pi / 3 * r) := by
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply le_of_mul_le_mul_left ?_ (show 0 < (2 : ℝ) ^ j by positivity)
    rw [show (2 : ℝ) ^ j * (2 * Real.pi / 3 * r) = 2 * Real.pi / 3 by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ j), mul_assoc, hrid, mul_one]]
    exact hp.le
  rw [norm_mul]
  calc
    _ ≤ (3 * (2 : ℝ) ^ j) *
        (4 * ‖z‖ * (2 * (2 * Real.pi / 3 * r)) ^ 2) := by
      refine mul_le_mul (chartCellMultiplier_oldUnits_norm_le hj hz ω q) ?_
        (norm_nonneg _) (by positivity)
      exact (chartFoldedKinetic_sub_centered_global_le D j ω z q).trans (by gcongr)
    _ = _ := by calc
      _ = ((64 * Real.pi ^ 2 / 3) * ‖z‖ * r) * ((2 : ℝ) ^ j * r) := by ring
      _ = _ := by rw [hrid, mul_one]

end TiltedIsing.Impl.Reference.GMT17Native
