-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalMultiplier
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Causal memory of the physical old-unit curvature variation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem item4Physical_ratio_divisor_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 96) :
    (95 / 96 : ℝ) ≤ ‖1 + z‖ := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  linarith

private theorem item4Physical_curvatureGain_le (A : AdaptedInfraredCutoffData) (k i : ℕ) :
    runningCurvatureGain A.shell 0 (1 / 96) k ≤ A.shell.dStar.val * memory (3 / 4) k i := by
  unfold runningCurvatureGain
  rw [← runningCurvatureRatio_eq_rpow (by norm_num : (1 / 96 : ℝ) < 1)]
  have hbase : (2 * (1 - (1 / 96 : ℝ)))⁻¹ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show -((3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -3 by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_natCast]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hpow]
    norm_num
  simp only [runningCurvatureRatio, infraredScale, pow_zero, div_one]
  rw [div_eq_mul_inv, ← inv_pow]
  apply mul_le_mul_of_nonneg_left _ A.shell.dStar.property.le
  calc
    _ ≤ ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = memory (3 / 4) k 0 := by
      unfold memory
      rw [Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ memory (3 / 4) k i := by
      unfold memory
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simp only [Nat.sub_zero]
      have h : ((k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k i
      linarith

/-- Vary the curvature parameter in the actual old-unit denominator.
Its derivative charges each earlier ratio with geometric memory.
The current ratio is absent from this parameter. -/
theorem physicalItem4_curvatureParameter_hasDerivAt_le
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z dz : ℕ → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1 / 96) :
    let μ t := (infraredScale A.shell k : ℂ) /
      criticalComplexCumulativeNormalization (physicalItem4RatioLine z dz t) (k - 1)
    let d := -μ 0 * physicalItem4PriorNormalizationTangent z dz (k - 1)
    HasDerivAt μ d 0 ∧
      ‖d‖ ≤ (96 / 95) * A.shell.dStar.val *
        ∑ i ∈ Finset.range (k - 1), memory (3 / 4) k (i + 1) * ‖dz (i + 1)‖ := by
  intro μ d
  let s : ℂ := infraredScale A.shell k
  let Z := criticalComplexCumulativeNormalization z (k - 1)
  let S := physicalItem4PriorNormalizationTangent z dz (k - 1)
  obtain ⟨hZ, hg⟩ := criticalComplexShell_ratio_le_gain A z (by norm_num : 0 ≤ (1 / 96 : ℝ))
    (by norm_num) hz k
  have hZne : Z ≠ 0 := norm_pos_iff.mp hZ
  have hLine₀ : physicalItem4RatioLine z dz 0 = z := by
    funext i
    simp [physicalItem4RatioLine]
  have hμ₀ : μ 0 = s / Z := by simp only [μ, hLine₀, s, Z]
  refine ⟨?_, ?_⟩
  · have hζ i (_ : i ≤ k - 1) : 1 + z i ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : 0 < (95 / 96 : ℝ)).trans_le
        (item4Physical_ratio_divisor_lower (hz i)))
    have h := physicalItem4_priorNormalization_hasDerivAt_of_guards z dz (k - 1) hζ
    have hd := (hasDerivAt_const (0 : ℂ) s).div h (by simpa only [hLine₀] using hZne)
    refine hd.congr_deriv ?_
    simp only [hLine₀, zero_mul, zero_sub, d, hμ₀]
    change -(s * (Z * S)) / Z ^ 2 = -(s / Z) * S
    field_simp [hZne]
  · rw [show d = -μ 0 * S from rfl, norm_mul, norm_neg]
    unfold S physicalItem4PriorNormalizationTangent
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hGain : ‖μ 0‖ ≤ A.shell.dStar.val * memory (3 / 4) k (i + 1) := by
      rw [hμ₀]
      exact hg.trans (item4Physical_curvatureGain_le A k (i + 1))
    have hInv : (‖1 + z (i + 1)‖)⁻¹ ≤ 96 / 95 := by
      have hdiv := item4Physical_ratio_divisor_lower (hz (i + 1))
      have hfrac : (0 : ℝ) < 95 / 96 := by norm_num
      calc
        _ ≤ (95 / 96 : ℝ)⁻¹ :=
          (inv_le_inv₀ (hfrac.trans_le hdiv) hfrac).mpr hdiv
        _ = _ := by norm_num
    rw [norm_div (dz (i + 1)) (1 + z (i + 1))]
    calc
      _ ≤ (A.shell.dStar.val * memory (3 / 4) k (i + 1)) * (‖dz (i + 1)‖ * (96 / 95)) := by
        rw [div_eq_mul_inv (‖dz (i + 1)‖)]
        exact mul_le_mul hGain (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans hGain)
      _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
