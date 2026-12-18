-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledInputCap
import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # Numerical reserves for the source disc and normalized shells -/

public section

namespace TiltedIsing.Impl.RG

private theorem packetFiveSelfConstant_le : jetKernelOneStepSelfConstant ≤ 125 := by
  unfold jetKernelOneStepSelfConstant
  exact ciSup_le jetKernelOneStep_self_sequence_bound

/-- A sufficiently wide field weight and the cold normalization estimate
pay the linear carry cost and both Wick reserves simultaneously
(§5.5.1 [`sec:bulk-sources`]). -/
theorem packetFive_runningFieldReserve_of_nearUnit {ζ : ℂ} {τ : ℝ}
    (hζ : ‖ζ - 1‖ ≤ 1 / 96) (hτ : 0 ≤ τ) (hτMax : τ ≤ 1 / 128) :
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
      ‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ 17 / 16 := by
  intro a
  have hRev := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hRev
  have hNorm : (95 / 96 : ℝ) ≤ ‖ζ‖ := by linarith
  have hPos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hNorm
  have ha : a ≤ 3 / 4 := by
    have hSqrt : (4 / 3 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hNorm])
    have hSqrtPos : 0 < Real.sqrt (2 * ‖ζ‖) := by linarith only [hSqrt]
    exact (div_le_iff₀ hSqrtPos).mpr (by nlinarith only [hSqrt])
  have hInv : ‖ζ‖⁻¹ ≤ 96 / 95 := by
    rw [inv_eq_one_div, div_le_iff₀ hPos]
    linarith only [hNorm]
  have hSelf : 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ 250 * (1 / 128 : ℝ)^2 := by
    calc
      _ ≤ (2 * 125) * τ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left packetFiveSelfConstant_le (by norm_num))
          (sq_nonneg _)
      _ ≤ (2 * 125) * (1 / 128 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hτMax 2) (by norm_num)
      _ = _ := by norm_num
  refine ⟨by linarith only [hNorm], by linarith only [ha, hτMax],
    by linarith only [ha, hτMax], ?_⟩
  linarith only [hInv, hSelf]

/-- Fixed linear growth and nonlinear budget for the all-scale
two-source bound. -/
theorem packetFive_runningGrowthReserve :
    (17 / 16 : ℝ) + 2 * (1 / 32) ≤ 9 / 8 ∧ (9 / 8 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  simpa only [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] using
    (Real.le_rpow_inv_iff_of_pos (x := (9 / 8 : ℝ)) (y := 2) (z := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num)

/-- The initial source mass can be made small on one disc before
the chart and source supports. This pays both the fixed-word geometric
series and the auxiliary marked input used by the running Wick expansion. -/
theorem packetFive_sourceDisc_of_geometricBudgets
    {A L σ B₀ : ℝ} (hA : 0 < A) (hL : 0 < L) (hσ : 0 < σ) (hB₀ : 0 < B₀)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ R : ℝ, 0 < R ∧ R < σ ∧ L * R < 1 ∧
      A * (L * R) / (1 - L * R) ≤ B₀ ∧
      D * ((R / σ) / (1 - R / σ)) ≤ B₀ := by
  let R := min (min (σ / 2) (1 / (2 * L)))
    (min (B₀ / (2 * A * L)) (σ * B₀ / (2 * (D + 1))))
  have hR : 0 < R := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hrσ : R ≤ σ / 2 := (min_le_left ..).trans (min_le_left ..)
  have hrL : R ≤ 1 / (2 * L) := (min_le_left ..).trans (min_le_right ..)
  have hrA : R ≤ B₀ / (2 * A * L) := (min_le_right ..).trans (min_le_left ..)
  have hrD : R ≤ σ * B₀ / (2 * (D + 1)) := (min_le_right ..).trans (min_le_right ..)
  have hLR : L * R ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hrL
    linarith only [h]
  have hFrac : R / σ ≤ 1 / 2 := (div_le_iff₀ hσ).mpr (by linarith only [hrσ])
  have hB₁ := (le_div_iff₀ (by positivity : 0 < 2 * A * L)).mp hrA
  have hB₂ := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp hrD
  refine ⟨R, hR, by linarith only [hrσ, hσ], hLR.trans_lt (by norm_num), ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith only [hLR])]
    have h := mul_le_mul_of_nonneg_left hLR hB₀.le
    nlinarith only [hB₁, h]
  · rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hFrac] : 0 < 1 - R / σ),
      ← mul_div_assoc, div_le_iff₀ hσ]
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hσ).mp hFrac)
      (show 0 ≤ B₀ by positivity)
    calc
      _ ≤ B₀ * σ - B₀ * R := by nlinarith only [hB₂, h, hR.le]
      _ = _ := by field_simp [hσ.ne'] <;> ring

end TiltedIsing.Impl.RG
