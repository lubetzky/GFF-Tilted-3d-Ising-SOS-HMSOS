-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
import TiltedIsing.Impl.Reference.GMT17NativeShellLine
import Mathlib.Tactic

/-! # The momentum radius for the cell displacement estimates

The folded inner line lives on a fixed annulus after rescaling by
the engineering scale. The radius below also applies to the line in
old field units, which differs by a scalar factor. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell

/-- On a positive shell index, the (C.3) line is supported between
the next plateau radius and the current support radius. -/
theorem chartInnerShell_radius_of_ne_zero {j : ℕ} (hj : 1 ≤ j)
    {p : ℝ × ℝ} (hp : shellLift j p ≠ 0) :
    Real.pi / 6 < (2 : ℝ) ^ j * momentumNorm p ∧
      (2 : ℝ) ^ j * momentumNorm p < 2 * Real.pi / 3 := by
  have hj' : 1 ≤ j + 1 := by omega
  have he (k : ℕ) (hk : 1 ≤ k) :
      cutoffLift k p = theta width ((2 : ℝ) ^ k * momentumNorm p) := by
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k - 1, by omega⟩
    rfl
  rw [shellLift, he j hj, he (j + 1) hj'] at hp
  have hr (k : ℕ) : 0 ≤ (2 : ℝ) ^ k * momentumNorm p :=
    mul_nonneg (by positivity) (momentumNorm_nonneg _)
  have hsucc : (2 : ℝ) ^ (j + 1) * momentumNorm p =
      2 * ((2 : ℝ) ^ j * momentumNorm p) := by rw [pow_succ]; ring
  constructor
  · by_contra! hb
    apply hp
    rw [(theta_one_iff width_pos width_le_half_pi (hr j)).mpr
      (by unfold width; linarith [Real.pi_pos]),
      (theta_one_iff width_pos width_le_half_pi (hr (j + 1))).mpr
      (by rw [hsucc]; unfold width; linarith [Real.pi_pos]), sub_self]
  · by_contra! hb
    apply hp
    rw [theta_zero width_pos width_le_half_pi (by unfold width; linarith [Real.pi_pos]),
      theta_zero width_pos width_le_half_pi (by rw [hsucc]; unfold width; linarith [Real.pi_pos]), sub_self]

/-- The Euclidean support bound controls both coordinate multipliers
in the later-shell displacement estimates. -/
theorem chartCellMultiplier_inner_radius_of_ne_zero (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z : ℂ) (ω : Fin 2) {q : ℝ × ℝ}
    (hq : chartCellMultiplier j z ω q ≠ 0) :
    momentumNorm q ≤
      (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val) * infraredScale D j := by
  let p := -chartCellMomentum q
  have hsh : shellLift j p ≠ 0 := by
    intro hz
    apply hq
    simp [chartCellMultiplier_eq, ← show p = -chartCellMomentum q by rfl, hz]
  have hp := (chartInnerShell_radius_of_ne_zero hj hsh).2
  have hnorm : momentumNorm q = Real.sqrt 2 * momentumNorm p := by
    unfold momentumNorm
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp [p, chartCellMomentum]
    ring
  have hr : momentumNorm p < (2 * Real.pi / 3) / (2 : ℝ) ^ j :=
    (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [hnorm]
  calc
    _ ≤ Real.sqrt 2 * ((2 * Real.pi / 3) / (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left hr.le (by positivity)
    _ = _ := by
      unfold infraredScale
      field_simp [D.dStar.property.ne']

/-- Spectral input for class preservation of the actual inner pairing:
the contracted momenta fit inside the cell sampling plateau. -/
theorem chartCellMultiplier_inner_on_plateau (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (z : ℂ) (ω : Fin 2) {q : ℝ × ℝ}
    (hq : chartCellMultiplier j z ω q ≠ 0) :
    momentumNorm q ≤ chartCellSampler.plateau D j := by
  refine (chartCellMultiplier_inner_radius_of_ne_zero D hj z ω hq).trans ?_
  change _ ≤ chartCellSamplingRadius D j
  rw [chartCellSamplingRadius_eq_scale D j hj]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (div_pos D.dStar.property (by positivity)).le

end TiltedIsing.Impl.Reference.GMT17Native
