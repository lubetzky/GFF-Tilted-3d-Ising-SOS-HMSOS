-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-! # Terminal normalization in the comparison with the zero seed -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem norm_add_one_bounds {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + z‖ ∧ ‖1 + z‖ ≤ 3 / 2 := by
  have hu := norm_add_le (1 : ℂ) z
  have hl := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at hl
  rw [norm_one] at hu
  exact ⟨by linarith, by linarith⟩

/-- A seed-forcing bound for beta vectors at one prescribed terminal ratio
controls both the unrescaled scalar defect and the increment defect after
each output uses its own ratio. The quartic carry is included before
changing the divisor and subtracted afterwards (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Restart_terminalDefects_of_betaDifference
    (B B₀ : JetFlowLocalVector) (l d z z₀ : ℂ) {E M m : ℝ}
    (hm : 0 < m) (hd : m ≤ ‖d‖)
    (hz : ‖z‖ ≤ 1 / 2) (hz₀ : ‖z₀‖ ≤ 1 / 2)
    (hB : ‖B - B₀‖ ≤ E) (hQ : ‖l / (1 + z)^2 + B₀.2.2‖ ≤ M)
    (hScalar : z - z₀ = (1 + z) * (B.2.1 0 0 - B₀.2.1 0 0) / d) :
    let q := l / (1 + z)^2
    let Q₀ := (1 + z)^2 * (q + B₀.2.2)
    ‖z - z₀‖ ≤ (3 / (2 * m)) * E ∧
      ‖(q + B.2.2 - l) - (Q₀ / (1 + z₀)^2 - l)‖ ≤ (1 + 18 * M / m) * E := by
  intro q Q₀
  have hSlope : ‖B.2.1 0 0 - B₀.2.1 0 0‖ ≤ E := by
    change ‖(B - B₀).2.1 0 0‖ ≤ E
    calc
      _ ≤ ‖(B - B₀).2.1 0‖ := norm_le_pi_norm _ _
      _ ≤ ‖(B - B₀).2.1‖ := norm_le_pi_norm _ _
      _ ≤ ‖(B - B₀).2‖ := le_max_left _ _
      _ ≤ ‖B - B₀‖ := le_max_right _ _
      _ ≤ E := hB
  have hQuartic : ‖B.2.2 - B₀.2.2‖ ≤ E := by
    change ‖(B - B₀).2.2‖ ≤ E
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hE := (norm_nonneg _).trans hB
  have hM := (norm_nonneg _).trans hQ
  obtain ⟨_, hζ⟩ := norm_add_one_bounds hz
  obtain ⟨hζ₀, hζ₀'⟩ := norm_add_one_bounds hz₀
  have hDefect : ‖z - z₀‖ ≤ (3 / (2 * m)) * E := by
    rw [hScalar, norm_div, norm_mul]
    have h : ‖1 + z‖ * ‖B.2.1 0 0 - B₀.2.1 0 0‖ ≤ (3 / 2) * E :=
      mul_le_mul hζ hSlope (norm_nonneg _) (by norm_num)
    calc
      _ ≤ ((3 / 2) * E) / ‖d‖ := div_le_div_of_nonneg_right h (norm_nonneg _)
      _ ≤ ((3 / 2) * E) / m := div_le_div_of_nonneg_left (by positivity) hm hd
      _ = _ := by ring
  refine ⟨hDefect, ?_⟩
  let a := 1 + z
  let b := 1 + z₀
  have hb : b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hζ₀)
  have hRatio : ‖(b^2 - a^2) / b^2‖ ≤ 12 * ‖z - z₀‖ := by
    rw [show b^2 - a^2 = (z₀ - z) * (b + a) by dsimp only [a, b]; ring,
      norm_div, norm_mul, norm_pow, norm_sub_rev z₀ z]
    have hs : ‖b + a‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
    have hb2 : (1 / 4 : ℝ) ≤ ‖b‖^2 := by nlinarith [sq_nonneg (‖b‖ - 1 / 2)]
    calc
      _ ≤ (‖z - z₀‖ * 3) / ‖b‖^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) (by positivity)
      _ ≤ (‖z - z₀‖ * 3) / (1 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hb2
      _ = _ := by ring
  have hEq : (q + B.2.2 - l) - (Q₀ / b^2 - l) =
      (B.2.2 - B₀.2.2) + (b^2 - a^2) / b^2 * (q + B₀.2.2) := by
    dsimp only [Q₀]
    change _ = _ + (b^2 - (1 + z)^2) / b^2 * _
    field_simp
    ring
  change ‖(q + B.2.2 - l) - (Q₀ / b^2 - l)‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖B.2.2 - B₀.2.2‖ + ‖(b^2 - a^2) / b^2 * (q + B₀.2.2)‖ := norm_add_le _ _
    _ ≤ E + (12 * ‖z - z₀‖) * M := by
      rw [norm_mul]
      exact add_le_add hQuartic (mul_le_mul hRatio hQ (norm_nonneg _) (by positivity))
    _ ≤ E + (12 * ((3 / (2 * m)) * E)) * M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDefect (show 0 ≤ (12 : ℝ) by norm_num)) hM)
    _ = (1 + 18 * M / m) * E := by ring

end TiltedIsing.Impl.Reference
