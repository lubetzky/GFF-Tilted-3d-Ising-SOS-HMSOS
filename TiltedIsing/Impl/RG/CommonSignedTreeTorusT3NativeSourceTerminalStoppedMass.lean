-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledCost

public section

namespace TiltedIsing.Impl.RG

/-- The stopped history's absolute chart growth fits the terminal
dimension-two norm when the initial shell has radius at most one. -/
theorem infraredScale_nativeSourceGrowth_le_terminal
    (D : InfraredShellData) (j : ℕ) (h₀ : infraredScale D 0 ≤ 1) :
    (7 / 3 : ℝ) ^ j ≤ infraredScale D j ^ (-(3 / 2 : ℝ)) := by
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  have hTwo : 0 < (2 : ℝ) ^ j := by positivity
  have hScale := infraredScale_eq_pow_mul D (Nat.zero_le j)
  simp only [Nat.sub_zero] at hScale
  have hInv : infraredScale D j ≤ ((2 : ℝ) ^ j)⁻¹ := by
    rw [← one_div, le_div_iff₀ hTwo]
    rw [mul_comm, ← hScale]
    exact h₀
  have hRoot : (7 / 6 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hBase : (7 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith
  calc
    (7 / 3 : ℝ) ^ j ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ j :=
      pow_le_pow_left₀ (by norm_num) hBase _
    _ = (2 : ℝ) ^ (3 / 2 * (j : ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
    _ = ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) := by
      rw [mul_comm, Real.rpow_natCast_mul (by norm_num)]
    _ = (((2 : ℝ) ^ j)⁻¹) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.inv_rpow hTwo.le, Real.rpow_neg hTwo.le, inv_inv]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hs hInv (by norm_num)

/-- The planar mass and the stopped chart error control the terminal chart
with a uniform constant in the prepared-row norm. -/
theorem sourcedTerminal_norm_le_of_stoppedChart
    (D : InfraredShellData) (J : ℕ) (h₀ : infraredScale D 0 ≤ 1)
    {Γ : AddSubgroup (ℤ × ℤ)} (v plane : SourcedJetChart Γ)
    {M B rate N : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hrate : 0 ≤ rate)
    (hPlane : ‖plane‖ ≤ (7 / 3 : ℝ) ^ J * M)
    (hWind : ‖v - plane‖ ≤
      (7 / 3 : ℝ) ^ J * (B * Real.exp (-rate * Real.sqrt (N * infraredScale D J)))) :
    ‖v‖ ≤ (M + B) * infraredScale D J ^ (-(3 / 2 : ℝ)) := by
  have hExp : Real.exp (-rate * Real.sqrt (N * infraredScale D J)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (Real.sqrt_nonneg _))
  have hWind' : ‖v - plane‖ ≤ (7 / 3 : ℝ) ^ J * B :=
    hWind.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hExp) (by positivity))
  calc
    ‖v‖ = ‖v - plane + plane‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - plane‖ + ‖plane‖ := norm_add_le _ _
    _ = ‖plane‖ + ‖v - plane‖ := add_comm _ _
    _ ≤ (7 / 3 : ℝ) ^ J * M + (7 / 3 : ℝ) ^ J * B := add_le_add hPlane hWind'
    _ = (M + B) * (7 / 3 : ℝ) ^ J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (infraredScale_nativeSourceGrowth_le_terminal D J h₀)
      (add_nonneg hM hB)

end TiltedIsing.Impl.RG
