-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
public import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
import Mathlib.Tactic

/-! # Comparing beta with the recomputed outgoing divisor

The slow quartic carry is divided by the outgoing normalization
on each branch. The estimate uses one area factor for the cell
and the field conversion for the native readout. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG.Packet3

/-- Uniform bounds on the inverse outgoing divisor on the half-disc. -/
private theorem chartOneAdd_inverse_le_two (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    1 + z ≠ 0 ∧ ‖(1 + z)⁻¹‖ ≤ 2 := by
  have hl : 1 / 2 ≤ ‖1 + z‖ := by
    have hh := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one] at hh
    linarith
  have hn : 0 < ‖1 + z‖ := by linarith
  refine ⟨norm_pos_iff.mp hn, ?_⟩
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) hl).trans_eq (by norm_num)

/-- With matching input quartics the measured increment error is
controlled by the raw quartic error plus the propagated divisor error. -/
theorem chartQuarticIncrement_sub_le_of_outgoingRatios (L l z ζ u : ℂ)
    (hz : ‖z‖ ≤ 1 / 2) (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖quarticIncrement L z u - quarticIncrement l ζ u‖ ≤
      4 * ‖L - l‖ + 16 * ‖l‖ * ‖z - ζ‖ := by
  obtain ⟨hzn, hzu⟩ := chartOneAdd_inverse_le_two z hz
  obtain ⟨hζn, hζu⟩ := chartOneAdd_inverse_le_two ζ hζ
  let A := (1 + z)⁻¹
  let B := (1 + ζ)⁻¹
  have hd : A - B = (ζ - z) * (A * B) := by
    dsimp only [A, B]
    field_simp [hzn, hζn]
    <;> ring
  have hp : ‖A * B‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul hzu hζu (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hi : ‖A - B‖ ≤ 4 * ‖z - ζ‖ := by
    rw [hd, norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsum : ‖A + B‖ ≤ 4 := (norm_add_le _ _).trans (by linarith only [hzu, hζu])
  have hA : ‖A ^ 2‖ ≤ 4 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hzu 2).trans_eq (by norm_num)
  have he : quarticIncrement L z u - quarticIncrement l ζ u =
      (L - l) * A ^ 2 + l * ((A - B) * (A + B)) := by
    simp only [quarticIncrement, div_eq_mul_inv, ← inv_pow, A, B]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖(L - l) * A ^ 2‖ ≤ 4 * ‖L - l‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (mul_comm _ _)
  have h₂ : ‖l * ((A - B) * (A + B))‖ ≤ 16 * ‖l‖ * ‖z - ζ‖ := by
    simp only [norm_mul]
    calc
      _ ≤ ‖l‖ * ((4 * ‖z - ζ‖) * 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi hsum (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = _ := by ring
  exact add_le_add h₁ h₂

/-- Physical-site beta comparison in both field conventions at the
independently recomputed ratios. The prescribed common cell quartic
is one half of the native quartic because the cell has two sites. -/
theorem chartQuarticIncrement_density_sub_le_of_outgoingRatios (L l z ζ w : ℂ)
    (hz : ‖z‖ ≤ 1 / 2) (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖quarticIncrement L z (w / 2) / 2 - quarticIncrement l ζ w / 4‖ ≤
      4 * ‖L / 2 - l / 4‖ + 16 * ‖l / 4‖ * ‖z - ζ‖ := by
  have h : quarticIncrement L z (w / 2) / 2 =
      quarticIncrement (L / 2) z (w / 4) := by unfold quarticIncrement; ring
  rw [h, ← chartQuarticIncrement_div_four l ζ w]
  exact chartQuarticIncrement_sub_le_of_outgoingRatios _ _ _ _ _ hz hζ

end TiltedIsing.Impl.Reference.GMT17Native
