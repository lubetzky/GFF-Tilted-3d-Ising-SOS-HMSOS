-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartMassSum
import Mathlib.Tactic

/-! # The series over the number of external legs

The chart coefficient `uvPlaneChartCoef ρ s n = ρ^(n+2) s^((n+2)/2-2) / (n+2)!` cancels the factorial
of the datum bound at `e = n + 2` external legs and leaves the geometric series in
`8 ρ √s / t`. `uvPlane_chartSeries_le` bounds `∑' n, ofReal (uvPlaneChartCoef ρ s n) * B (n+2)`, `B`
the right-hand side of `uvPlaneRootsDiffMass_le_of_notKept_two` with the decay factor `E`, by
`E` times the constant `uvPlaneChartSeriesConst`; the carry term of `e = 2` contributes
`ofReal (uvPlaneChartCoef ρ s 0) * Q / ofReal (t^2)`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The chart coefficient times the factorial. -/
theorem uvPlaneChartCoef_mul_factorial {ρ s : ℝ} (hs : 0 < s) (n : ℕ) :
    uvPlaneChartCoef ρ s n * ((n + 2).factorial : ℝ) = (s⁻¹) ^ 2 * (ρ * Real.sqrt s) ^ (n + 2) := by
  unfold uvPlaneChartCoef
  have hf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hrp : s ^ ((n + 2 : ℝ) / 2 - 2) = (Real.sqrt s) ^ (n + 2) * (s⁻¹) ^ 2 := by
    rw [Real.rpow_sub hs, show ((n + 2 : ℝ) / 2) = (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_mul hs.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    ring
  rw [hrp, mul_pow]
  field_simp

/-- The ratio of the series. -/
theorem uvPlane_ofReal_sqrt_mul_inv {ρ s t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) :
    ENNReal.ofReal (ρ * Real.sqrt s) * (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal (ρ * Real.sqrt s / t) := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (p := ρ * Real.sqrt s) (q := t⁻¹) (by positivity),
    ENNReal.ofReal_inv_of_pos ht]

/-- **One term of the series.** -/
theorem uvPlane_chartSeries_term_le {ρ s t : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (ht : 0 < t) (n : ℕ)
    (E cap Q Den : ℝ≥0∞) :
    ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
      (E * ((((n + 2).factorial : ℝ≥0∞) * cap + (if n + 2 = 2 then Q else 0)) /
          ENNReal.ofReal (t ^ (n + 2))) +
        (2 ^ (3 * (n + 2) - 2) * ((n + 2).factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ (n + 2) *
          (E * (cap + Q / 2))) / Den) ≤
      E * (ENNReal.ofReal ((s⁻¹) ^ 2) * (cap + (cap + Q / 2) / Den) *
          ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)) ^ (n + 2) +
        (if n = 0 then ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * Q / ENNReal.ofReal (t ^ 2)
          else 0)) := by
  set W : ℝ≥0∞ := ENNReal.ofReal (uvPlaneChartCoef ρ s n) with hW
  set F : ℝ≥0∞ := ((n + 2).factorial : ℝ≥0∞) with hF
  set T : ℝ≥0∞ := (ENNReal.ofReal t)⁻¹ with hT
  set x : ℝ := ρ * Real.sqrt s / t with hx
  set S : ℝ≥0∞ := ENNReal.ofReal ((s⁻¹) ^ 2) with hS
  have hx0 : 0 ≤ x := by positivity
  have hWF : W * F = S * ENNReal.ofReal (ρ * Real.sqrt s) ^ (n + 2) := by
    rw [hW, hF, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (uvPlaneChartCoef_nonneg hρ hs.le n),
      uvPlaneChartCoef_mul_factorial hs, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (p := ρ * Real.sqrt s) (by positivity)]
  have hWFT : W * F * T ^ (n + 2) = S * ENNReal.ofReal x ^ (n + 2) := by
    rw [hWF, mul_assoc, ← mul_pow, hT, uvPlane_ofReal_sqrt_mul_inv hρ ht]
  have hTt : (ENNReal.ofReal (t ^ (n + 2)))⁻¹ = T ^ (n + 2) := by
    rw [ENNReal.ofReal_pow ht.le, ENNReal.inv_pow]
  have h8 : (2 : ℝ≥0∞) ^ (3 * (n + 2) - 2) ≤ 8 ^ (n + 2) := by
    calc (2 : ℝ≥0∞) ^ (3 * (n + 2) - 2) ≤ 2 ^ (3 * (n + 2)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      _ = 8 ^ (n + 2) := by rw [pow_mul]; norm_num
  have hx8 : ENNReal.ofReal x ^ (n + 2) ≤ ENNReal.ofReal (8 * x) ^ (n + 2) :=
    pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith)) _
  have h8x : (8 : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal x ^ (n + 2) =
      ENNReal.ofReal (8 * x) ^ (n + 2) := by
    rw [← mul_pow, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : (2 : ℝ≥0∞) ^ (3 * (n + 2) - 2) * (S * ENNReal.ofReal x ^ (n + 2)) ≤
      S * ENNReal.ofReal (8 * x) ^ (n + 2) := by
    calc (2 : ℝ≥0∞) ^ (3 * (n + 2) - 2) * (S * ENNReal.ofReal x ^ (n + 2))
        ≤ 8 ^ (n + 2) * (S * ENNReal.ofReal x ^ (n + 2)) := by gcongr
      _ = S * ENNReal.ofReal (8 * x) ^ (n + 2) := by rw [← h8x]; ring
  have h1 : S * ENNReal.ofReal x ^ (n + 2) ≤ S * ENNReal.ofReal (8 * x) ^ (n + 2) := by
    gcongr
  have hcarry : W * (E * ((if n + 2 = 2 then Q else 0) / ENNReal.ofReal (t ^ (n + 2)))) ≤
      E * (if n = 0 then ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * Q / ENNReal.ofReal (t ^ 2)
          else 0) := by
    by_cases hn : n = 0
    · subst hn
      rw [if_pos (by norm_num : (0 : ℕ) + 2 = 2), if_pos rfl]
      refine le_of_eq ?_
      simp only [hW, zero_add, div_eq_mul_inv]
      ring
    · have : n + 2 ≠ 2 := by omega
      simp [this, hn]
  calc W * (E * (((F * cap) + (if n + 2 = 2 then Q else 0)) / ENNReal.ofReal (t ^ (n + 2))) +
        (2 ^ (3 * (n + 2) - 2) * F * T ^ (n + 2) * (E * (cap + Q / 2))) / Den)
      = E * cap * (W * F * T ^ (n + 2)) + W * (E * ((if n + 2 = 2 then Q else 0) /
            ENNReal.ofReal (t ^ (n + 2)))) +
          E * ((cap + Q / 2) / Den) * (2 ^ (3 * (n + 2) - 2) * (W * F * T ^ (n + 2))) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv (if n + 2 = 2 then Q else 0),
          div_eq_mul_inv (cap + Q / 2), hTt]
        ring
    _ ≤ E * cap * (S * ENNReal.ofReal (8 * x) ^ (n + 2)) +
          E * (if n = 0 then ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * Q / ENNReal.ofReal (t ^ 2)
            else 0) +
          E * ((cap + Q / 2) / Den) * (S * ENNReal.ofReal (8 * x) ^ (n + 2)) := by
        rw [hWFT]
        exact add_le_add (add_le_add (by gcongr) hcarry) (by gcongr)
    _ = _ := by ring

/-- **The series over the external count.** -/
theorem uvPlane_chartSeries_le {ρ s t : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (ht : 0 < t)
    (hr : 8 * (ρ * Real.sqrt s / t) < 1) (E cap Q Den : ℝ≥0∞) :
    ∑' n : ℕ, ENNReal.ofReal (uvPlaneChartCoef ρ s n) *
      (E * ((((n + 2).factorial : ℝ≥0∞) * cap + (if n + 2 = 2 then Q else 0)) /
          ENNReal.ofReal (t ^ (n + 2))) +
        (2 ^ (3 * (n + 2) - 2) * ((n + 2).factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ (n + 2) *
          (E * (cap + Q / 2))) / Den) ≤
      E * (ENNReal.ofReal ((s⁻¹) ^ 2) * (cap + (cap + Q / 2) / Den) *
          (ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)) ^ 2 *
            (1 - ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)))⁻¹) +
        ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * Q / ENNReal.ofReal (t ^ 2)) := by
  set y : ℝ≥0∞ := ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)) with hy
  set a : ℝ≥0∞ := ENNReal.ofReal ((s⁻¹) ^ 2) * (cap + (cap + Q / 2) / Den) with ha
  set c : ℝ≥0∞ := ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * Q / ENNReal.ofReal (t ^ 2) with hc
  have hy1 : y < 1 := by
    rw [hy]
    exact (ENNReal.ofReal_lt_one).mpr hr
  calc _ ≤ ∑' n : ℕ, E * (a * y ^ (n + 2) + (if n = 0 then c else 0)) :=
        ENNReal.tsum_le_tsum fun n => uvPlane_chartSeries_term_le hρ hs ht n E cap Q Den
    _ = E * (a * (y ^ 2 * (1 - y)⁻¹) + c) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
        congr 2
        · congr 1
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
          ring
        · exact (tsum_eq_single 0 (fun n hn => by simp [hn])).trans (by simp)
    _ = _ := rfl

end TiltedIsing.Impl.RG.Packet3
