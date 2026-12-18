-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledCost

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Recover the half-reserve for the regular scalar comparison from the
actual prefix mass and its winding error. The dyadic scale pays the
growth in the sourced charts uniformly through the stop. -/
theorem s8Stopped_scalarReserve_of_prefixMass_and_error
    (D : InfraredShellData) {j : ℕ} {Λ B M error rate N ordinary actual plane : ℝ}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hError : 0 ≤ error) (hRate : 0 ≤ rate)
    (hOrdinary : ordinary ≤ B) (hPlane : plane ≤ (7 / 3 : ℝ)^j * M)
    (hActual : actual ≤ plane +
      (7 / 3 : ℝ)^j * (error * Real.exp (-rate * Real.sqrt (N * infraredScale D j))))
    (hCap : Λ * B + Λ * infraredScale D 0 ^ 2 * (M + error) ≤ 1 / 2) :
    Λ * ordinary + Λ * infraredScale D j ^ 2 * max actual plane ≤ 1 / 2 := by
  have hGrowth : 0 ≤ (7 / 3 : ℝ)^j := by positivity
  have hExp : Real.exp (-rate * Real.sqrt (N * infraredScale D j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate) (Real.sqrt_nonneg _))
  have hBoth : max actual plane ≤ (7 / 3 : ℝ)^j * (M + error) := by
    rw [mul_add]
    refine max_le ?_ (hPlane.trans (le_add_of_nonneg_right (mul_nonneg hGrowth hError)))
    refine hActual.trans (add_le_add hPlane ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hError hExp) hGrowth
  have hDyadic : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
  have hScale := (infraredScale_sq_mul_nativeSourceGrowth_le D j).trans
    (mul_le_of_le_one_right (sq_nonneg (infraredScale D 0)) hDyadic)
  calc
    _ ≤ Λ * B + Λ * infraredScale D j ^ 2 * ((7 / 3 : ℝ)^j * (M + error)) :=
      add_le_add (mul_le_mul_of_nonneg_left hOrdinary hΛ)
        (mul_le_mul_of_nonneg_left hBoth (mul_nonneg hΛ (sq_nonneg _)))
    _ = Λ * B + Λ * (infraredScale D j ^ 2 * (7 / 3 : ℝ)^j) * (M + error) := by ring
    _ ≤ Λ * B + Λ * infraredScale D 0 ^ 2 * (M + error) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hΛ)
        (add_nonneg hM hError))
    _ ≤ 1 / 2 := hCap

end TiltedIsing.Impl.RG.Packet3

end
