-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-!
# The scalar coordinate of the finite normalized logarithm

The empty exterior word in the UV restart records whether the scalar
weight vanishes. At scalar weight zero the total Lean logarithm evaluates
to a negative harmonic sum. Convergence of the scalar coordinate to zero
therefore requires eventual nonvanishing of the finite vacuum weight.
-/

public section

namespace TiltedIsing.Impl.Reference.TwoBlock

open Filter
open scoped Topology

/-- The scalar part is zero at a nonzero vacuum and is a negative harmonic
sum at a zero vacuum. -/
theorem scalarPart_logNormalized_eq (m : ℕ) (W : Alg m) :
    scalarPart (logNormalized W) =
      if scalarPart W = 0 then -(∑ k ∈ Finset.range (4 * m + 2), ((k + 1 : ℕ) : ℂ)⁻¹)
      else 0 := by
  classical
  unfold logNormalized
  simp only [map_sum, map_smul, scalarPart_pow, map_sub, scalarPart_one, smul_eq_mul]
  by_cases h : scalarPart W = 0
  · rw [if_pos h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, inv_zero, zero_mul, zero_sub, pow_succ, div_eq_mul_inv]
    calc
      _ = ((-1 : ℂ) * -1) ^ k * (-(((k + 1 : ℕ) : ℂ)⁻¹)) := by rw [mul_pow]; ring
      _ = _ := by simp
  · rw [if_neg h, inv_mul_cancel₀ h, sub_self]
    exact Finset.sum_eq_zero fun k _ => by simp

/-- On a fixed carrier the empty coefficient tends to its normalized value
exactly when the finite vacuum factor is eventually nonzero. -/
theorem tendsto_scalarPart_logNormalized_zero_iff {ι : Type*} (l : Filter ι) (m : ℕ)
    (W : ι → Alg m) :
    Tendsto (fun i => scalarPart (logNormalized (W i))) l (𝓝 0) ↔
      ∀ᶠ i in l, scalarPart (W i) ≠ 0 := by
  let H : ℂ := ∑ k ∈ Finset.range (4 * m + 2), ((k + 1 : ℕ) : ℂ)⁻¹
  have hH : H ≠ 0 := by
    have hp : 0 < ∑ k ∈ Finset.range (4 * m + 2), ((k + 1 : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_pos
      · intro k _
        positivity
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    have he : H = ((∑ k ∈ Finset.range (4 * m + 2), ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp [H]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  constructor
  · intro h
    have hnorm : 0 < ‖H‖ := norm_pos_iff.mpr hH
    filter_upwards [Metric.tendsto_nhds.mp h _ hnorm] with i hi
    intro hzero
    rw [scalarPart_logNormalized_eq, if_pos hzero, dist_zero_right] at hi
    change ‖-H‖ < ‖H‖ at hi
    rw [norm_neg] at hi
    exact lt_irrefl _ hi
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi
    rw [scalarPart_logNormalized_eq, if_neg hi]

end TiltedIsing.Impl.Reference.TwoBlock

