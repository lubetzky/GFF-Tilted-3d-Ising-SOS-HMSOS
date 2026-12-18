-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
import Mathlib.Tactic

/-! # Elementary estimates for the Ward multiplier

The scalar prefactors of the Ward multiplier near `k = 0`: `v̂(k)² = exp(-|𝓜⁻¹k|²/2)` satisfies
`1 - v̂² ≤ Λ ‖k‖²`, and the rational functions `1/(1-τ²s²)` and `s/(1-τ²s²)` of `s = v̂ ∈ (0,1]` are
Lipschitz in `1 - s²` for `|τ| < 1`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

theorem packet8WardGaussian_zero (P : GMT20Parameters) : packet8WardGaussian P 0 = 1 := by
  simp [packet8WardGaussian, GMT20Parameters.chartInv]

theorem packet8WardGaussian_pos (P : GMT20Parameters) (k : ℝ × ℝ) : 0 < packet8WardGaussian P k :=
  Real.exp_pos _

theorem packet8WardGaussian_le_one (P : GMT20Parameters) (k : ℝ × ℝ) :
    packet8WardGaussian P k ≤ 1 := by
  unfold packet8WardGaussian
  apply Real.exp_le_one_iff.2
  have h1 := sq_nonneg (P.chartInv k).1
  have h2 := sq_nonneg (P.chartInv k).2
  linarith

/-- The constant of `1 - v̂(k)² ≤ Λ ‖k‖²`. -/
noncomputable def packet8WardLambda (P : GMT20Parameters) : ℝ :=
  (P.sqrtDisc⁻¹) ^ 2 * (((|P.alpha2| + |P.beta2|) ^ 2 + (|P.alpha1| + |P.beta1|) ^ 2) / 2)

theorem packet8WardLambda_nonneg (P : GMT20Parameters) : 0 ≤ packet8WardLambda P := by
  unfold packet8WardLambda; positivity

theorem one_sub_gaussian_sq_le (P : GMT20Parameters) (k : ℝ × ℝ) :
    1 - packet8WardGaussian P k ^ 2 ≤ packet8WardLambda P * ‖k‖ ^ 2 := by
  have hs : packet8WardGaussian P k ^ 2 =
      Real.exp (-(((P.chartInv k).1 ^ 2 + (P.chartInv k).2 ^ 2) / 2)) := by
    unfold packet8WardGaussian
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hs]
  have h1 : 1 - Real.exp (-(((P.chartInv k).1 ^ 2 + (P.chartInv k).2 ^ 2) / 2)) ≤
      ((P.chartInv k).1 ^ 2 + (P.chartInv k).2 ^ 2) / 2 := by
    have := Real.add_one_le_exp (-(((P.chartInv k).1 ^ 2 + (P.chartInv k).2 ^ 2) / 2))
    linarith
  refine h1.trans ?_
  have hk1 : |k.1| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_fst_le k
  have hk2 : |k.2| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_snd_le k
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
  have hsd : 0 ≤ P.sqrtDisc⁻¹ := inv_nonneg.2 P.sqrtDisc_pos.le
  have hc1 : |(P.chartInv k).1| ≤ P.sqrtDisc⁻¹ * ((|P.alpha2| + |P.beta2|) * ‖k‖) := by
    simp only [GMT20Parameters.chartInv]
    rw [abs_mul, abs_of_nonneg hsd]
    refine mul_le_mul_of_nonneg_left ?_ hsd
    calc |-P.alpha2 * k.1 - P.beta2 * k.2| ≤ |-P.alpha2 * k.1| + |P.beta2 * k.2| := abs_sub _ _
      _ = |P.alpha2| * |k.1| + |P.beta2| * |k.2| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |P.alpha2| * ‖k‖ + |P.beta2| * ‖k‖ := by gcongr
      _ = (|P.alpha2| + |P.beta2|) * ‖k‖ := by ring
  have hc2 : |(P.chartInv k).2| ≤ P.sqrtDisc⁻¹ * ((|P.alpha1| + |P.beta1|) * ‖k‖) := by
    simp only [GMT20Parameters.chartInv]
    rw [abs_mul, abs_of_nonneg hsd]
    refine mul_le_mul_of_nonneg_left ?_ hsd
    calc |P.alpha1 * k.1 + P.beta1 * k.2| ≤ |P.alpha1 * k.1| + |P.beta1 * k.2| := abs_add_le _ _
      _ = |P.alpha1| * |k.1| + |P.beta1| * |k.2| := by rw [abs_mul, abs_mul]
      _ ≤ |P.alpha1| * ‖k‖ + |P.beta1| * ‖k‖ := by gcongr
      _ = (|P.alpha1| + |P.beta1|) * ‖k‖ := by ring
  have e1 : (P.chartInv k).1 ^ 2 ≤ (P.sqrtDisc⁻¹ * ((|P.alpha2| + |P.beta2|) * ‖k‖)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
  have e2 : (P.chartInv k).2 ^ 2 ≤ (P.sqrtDisc⁻¹ * ((|P.alpha1| + |P.beta1|) * ‖k‖)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc2 2
  unfold packet8WardLambda
  nlinarith [e1, e2]

/-- `|1/(1-Ts²) - 1/(1-T)| ≤ (1-s²)/(1-T)²` and `|s/(1-Ts²) - 1/(1-T)| ≤ 2(1-s²)/(1-T)²`
for `0 ≤ T < 1`, `0 ≤ s ≤ 1`. -/
theorem inv_one_sub_lipschitz {T s : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |1 / (1 - T * s ^ 2) - 1 / (1 - T)| ≤ (1 - s ^ 2) / (1 - T) ^ 2 ∧
      |s / (1 - T * s ^ 2) - 1 / (1 - T)| ≤ 2 * (1 - s ^ 2) / (1 - T) ^ 2 := by
  have hv : 0 < 1 - T := by linarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs2' : 0 ≤ 1 - s ^ 2 := by linarith
  have hu : 1 - T ≤ 1 - T * s ^ 2 := by nlinarith [mul_nonneg hT0 hs2']
  have hu0 : 0 < 1 - T * s ^ 2 := lt_of_lt_of_le hv hu
  constructor
  · have e1 : 1 / (1 - T * s ^ 2) - 1 / (1 - T) =
        -(T * (1 - s ^ 2)) / ((1 - T * s ^ 2) * (1 - T)) := by field_simp; ring
    rw [e1, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T * (1 - s ^ 2)),
      abs_of_pos (by positivity : 0 < (1 - T * s ^ 2) * (1 - T))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : T * (1 - s ^ 2) ≤ 1 - s ^ 2 := by nlinarith
    have h2 : (1 - T) ^ 2 ≤ (1 - T * s ^ 2) * (1 - T) := by nlinarith
    calc T * (1 - s ^ 2) * (1 - T) ^ 2 ≤ (1 - s ^ 2) * (1 - T) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ (1 - s ^ 2) * ((1 - T * s ^ 2) * (1 - T)) := mul_le_mul_of_nonneg_left h2 hs2'
  · have e1 : s / (1 - T * s ^ 2) - 1 / (1 - T) =
        -((1 - s) * (1 + T * s)) / ((1 - T * s ^ 2) * (1 - T)) := by
      have h1 : (1 - T * s ^ 2) ≠ 0 := hu0.ne'
      have h2 : (1 - T) ≠ 0 := hv.ne'
      rw [div_sub_div _ _ h1 h2]
      congr 1
      ring
    have hs3 : 0 ≤ 1 - s := by linarith
    have hs4 : 1 - s ≤ 1 - s ^ 2 := by nlinarith
    have hTs : T * s ≤ 1 := by nlinarith
    rw [e1, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1 - s) * (1 + T * s)),
      abs_of_pos (by positivity : 0 < (1 - T * s ^ 2) * (1 - T))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 - s) * (1 + T * s) ≤ 2 * (1 - s ^ 2) := by nlinarith [mul_nonneg hs3 (by positivity : 0 ≤ T * s)]
    have h2 : (1 - T) ^ 2 ≤ (1 - T * s ^ 2) * (1 - T) := by nlinarith
    calc (1 - s) * (1 + T * s) * (1 - T) ^ 2 ≤ 2 * (1 - s ^ 2) * (1 - T) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ 2 * (1 - s ^ 2) * ((1 - T * s ^ 2) * (1 - T)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

end TiltedIsing.Impl.RG.Weak51
