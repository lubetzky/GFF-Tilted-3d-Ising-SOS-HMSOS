-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCarry
public import TiltedIsing.Impl.RG.JetKernelSharpSmallness
import Mathlib.Tactic

/-!
# Choosing the degree reserve before the small history

Order of constants. A sufficiently large fixed degree
weight supplies both the normalization reserve and a strict gap between
the sharp carry exponent and the desired geometric rate.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The normalization factor is uniformly at most `3/4`
throughout the near-unit history disc. -/
theorem jetSharp_normalization_reserve (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  have hrev := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hrev
  have hz : (95 / 48 : ℝ) ≤ 2 * ‖ζ‖ := by linarith
  have hpow : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) ≤ (95 / 48 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by norm_num)
  have hsquare : ((95 / 48 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = 48 / 95 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 95 / 48)]
    norm_num
  have hp := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 95 / 48) (-(1 / 2 : ℝ))
  have hb : (95 / 48 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by nlinarith
  exact hpow.trans hb

/-- A fixed degree weight supplies the two reserves uniformly in the
normalization ratio. The choice precedes the history and every scale. -/
theorem jetSharp_degree_reserve (q₀ cR Cs cΓ q : ℝ) (hgap : q₀ < q) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧
      q₀ + 4 * cR * Cs * (Real.sqrt cΓ / ρ) ^ 2 < q ∧
      ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
  let f : ℝ → ℝ := fun t => q₀ + 4 * cR * Cs * (Real.sqrt cΓ * t) ^ 2
  let g : ℝ → ℝ := fun t => 4 * (Real.sqrt cΓ * t)
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hf0 : f 0 < q := by simpa [f] using hgap
  have hg0 : g 0 < 1 / 4 := by norm_num [g]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t < q ∧ g t < 1 / 4 :=
    (hf.tendsto.eventually_lt_const hf0).and (hg.tendsto.eventually_lt_const hg0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min (r / 2) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist : dist t 0 < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htr
  obtain ⟨hft, hgt⟩ := hball hdist
  refine ⟨t⁻¹, (one_le_inv₀ ht).mpr ht1, ?_, ?_⟩
  · simpa only [f, div_inv_eq_mul] using hft
  · intro ζ hζ
    have hz := jetSharp_normalization_reserve ζ hζ
    have hgt' : 4 * (Real.sqrt cΓ / t⁻¹) < 1 / 4 := by
      simpa only [g, div_inv_eq_mul] using hgt
    linarith

/-- The requested `7/8` rate is strictly weaker than the sharp carry rate. -/
theorem jetSharp_rate_gap :
    (2 : ℝ) ^ (-(15 / 16 : ℝ)) < (2 : ℝ) ^ (-(7 / 8 : ℝ)) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

end TiltedIsing.Impl.RG
