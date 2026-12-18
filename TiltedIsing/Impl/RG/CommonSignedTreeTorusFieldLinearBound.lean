-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Bounds for continuous maps on the original exterior carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A continuous complex linear map has a norm bound when the domain's
scalar action has its complex norm estimate. The estimate on the scalar
action can be supplied using the original algebra norm. -/
theorem linearMap_norm_le_of_continuous_and_smul_le
    {A B : Type*} [NormedAddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (L : A →ₗ[ℂ] B)
    (hL : Continuous L) (hSmul : ∀ (c : ℂ) (x : A), ‖c • x‖ ≤ ‖c‖ * ‖x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ := by
  have hC : ContinuousAt L (0 : A) := hL.continuousAt
  obtain ⟨δ,hδ,hδL⟩ := Metric.continuousAt_iff.mp hC 1 zero_lt_one
  refine ⟨2/δ,div_pos (by norm_num) hδ,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t := δ / (2*‖x‖)
  have ht : 0 < t := div_pos hδ (by positivity)
  have htNorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have htMul : t * ‖x‖ = δ/2 := by
    dsimp only [t]
    field_simp [ne_of_gt hx'] <;> ring
  have htDist : dist ((t : ℂ) • x) 0 < δ := by
    rw [dist_zero_right]
    exact (hSmul _ _).trans_lt (by rw [htNorm,htMul]; linarith)
  have hNorm := hδL htDist
  rw [map_zero, dist_zero_right, map_smul, norm_smul, htNorm] at hNorm
  have hBound : ‖L x‖ ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hNorm.le)
  refine hBound.trans_eq ?_
  dsimp only [t]
  rw [one_div_div, div_mul_eq_mul_div]

end TiltedIsing.Impl.RG.Packet3

