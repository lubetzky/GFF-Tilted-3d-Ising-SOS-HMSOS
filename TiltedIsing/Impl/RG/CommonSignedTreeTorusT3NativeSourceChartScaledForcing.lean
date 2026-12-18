-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

/-- The signed ordinary chart discrepancy and the one-shell planar
defect both multiply the planar sourced mass. A common rate at the
receiving scale and the next word-budget power bound their sum. -/
theorem sourcedChart_scaledForcing_le_of_bulk_and_planar
    (D : InfraredShellData) (j : ℕ) {N c cBulk cPlanar Λ E K M b w : ℝ}
    (hN : 0 ≤ N) (hc : 0 ≤ c) (hBulkRate : c ≤ cBulk) (hPlanarRate : c ≤ cPlanar)
    (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hK : 0 ≤ K) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hBulk : b ≤ E * Real.exp (-cBulk * Real.sqrt (N * infraredScale D j)))
    (hMass : w ≤ (7 / 3 : ℝ) ^ j * M) :
    2 * (Λ * b * w) + K * Real.exp (-cPlanar * Real.sqrt (N * infraredScale D j)) * w ≤
      (7 / 3 : ℝ) ^ (j + 1) *
        (((2 * Λ * E + K) * M) * Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1)))) := by
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  have hs' : infraredScale D (j + 1) ≤ infraredScale D j := by
    rw [infraredScale_succ]
    linarith
  have hExp {q : ℝ} (hq : c ≤ q) :
      Real.exp (-q * Real.sqrt (N * infraredScale D j)) ≤
        Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1))) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs' hN)) hc
    have h' := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (N * infraredScale D j))
    linarith only [h, h']
  let p := Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1)))
  have hBp : b ≤ E * p := hBulk.trans (mul_le_mul_of_nonneg_left (hExp hBulkRate) hE)
  have hKp : K * Real.exp (-cPlanar * Real.sqrt (N * infraredScale D j)) ≤ K * p :=
    mul_le_mul_of_nonneg_left (hExp hPlanarRate) hK
  calc
    _ ≤ 2 * (Λ * (E * p) * w) + K * p * w :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBp hΛ) hw) (by norm_num))
        (mul_le_mul_of_nonneg_right hKp hw)
    _ = ((2 * Λ * E + K) * p) * w := by ring
    _ ≤ ((2 * Λ * E + K) * p) * ((7 / 3 : ℝ) ^ j * M) :=
      mul_le_mul_of_nonneg_left hMass (by dsimp [p]; positivity)
    _ = (7 / 3 : ℝ) ^ j * (((2 * Λ * E + K) * M) * p) := by ring
    _ ≤ _ := by
      change _ ≤ (7 / 3 : ℝ) ^ (j + 1) * (((2 * Λ * E + K) * M) * p)
      apply mul_le_mul_of_nonneg_right _ (by dsimp [p]; positivity)
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)

end TiltedIsing.Impl.RG
