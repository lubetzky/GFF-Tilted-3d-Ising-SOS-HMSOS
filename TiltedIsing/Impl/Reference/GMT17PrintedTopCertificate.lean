-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopIncrementCertificate
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopIncrement
import Mathlib.Tactic

/-! # The explicit top-shell certificate before trajectory identification

This calculation needs the two bare top contractions. It applies to
the first normalized quartic once those contractions have been identified
with the printed jets on slow tests.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter Topology

/-- The normalized successor computed from the explicit bare top
contractions, with the outgoing square divisor of (6.49), p. 54. -/
noncomputable def explicitBareTopQuartic (a : ℝ) : ℂ :=
  ((bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a))) /
    (1 + planeRatio (planeFastContribution 0 (planeBare a))) ^ 2

private theorem explicitBareTopQuartic_increment (a : ℝ)
    (h : 1 + planeRatio (planeFastContribution 0 (planeBare a)) ≠ 0) :
    explicitBareTopQuartic a - (bareCoordinate a : ℂ) =
      let z := planeRatio (planeFastContribution 0 (planeBare a))
      (planeEll (planeFastContribution 0 (planeBare a)) -
        (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / (1 + z) ^ 2 := by
  unfold explicitBareTopQuartic
  dsimp only
  field_simp [h]
  ring

/-- The positive signed coefficient makes the explicit first normalized
quartic move on a punctured interval, for the top contraction alone. -/
theorem explicitBareTopQuartic_ne_initial :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r →
      explicitBareTopQuartic a ≠ (bareCoordinate a : ℂ) := by
  have hq : planeTopQuadraticEllCoeff - 2 * planeTopLinearRatioCoeff ≠ 0 := by
    rw [planeTopQuadraticEllCoeff_sub_two_linearRatio_eq_incrementIntegral]
    exact_mod_cast planeTopIncrementIntegral_pos.ne'
  have hδ := planeTopScaledIncrement_tendsto.eventually_ne hq
  have hz := topRatio_tendsto_zero_of_scaled_limit planeTopNormalizedRatio_tendsto
  have hz' : Tendsto (fun a : ℝ => 1 + planeRatio (planeFastContribution 0 (planeBare a)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using hz.const_add (1 : ℂ)
  have hf := hδ.and (hz'.eventually_ne one_ne_zero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hf
  refine ⟨r, hr, fun a ha har he => ?_⟩
  have ha' : a ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ :=
    ⟨by simpa [Real.dist_eq] using har, abs_pos.mp ha⟩
  obtain ⟨hn, hd⟩ := hball ha'
  apply hn
  change
    ((planeEll (planeFastContribution 0 (planeBare a)) -
      (bareCoordinate a : ℂ) * (2 * planeRatio (planeFastContribution 0 (planeBare a)) +
        planeRatio (planeFastContribution 0 (planeBare a)) ^ 2)) /
      (1 + planeRatio (planeFastContribution 0 (planeBare a))) ^ 2) /
      (bareCoordinate a : ℂ) ^ 2 = 0
  rw [← explicitBareTopQuartic_increment a hd, he, sub_self, zero_div]

/-- Once the two first jets have been identified with their explicit
contractions, the normalized readout cannot equal the initial quartic. -/
theorem first_ne_initial_of_top_jets :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r → ∀ ell z : ℝ,
      (ell : ℂ) = (bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a)) →
      (z : ℂ) = planeRatio (planeFastContribution 0 (planeBare a)) →
      ell / (1 + z) ^ 2 ≠ bareCoordinate a := by
  obtain ⟨r, hr, h⟩ := explicitBareTopQuartic_ne_initial
  refine ⟨r, hr, fun a ha har ell z he hz hflat => h a ha har ?_⟩
  unfold explicitBareTopQuartic
  rw [← he, ← hz]
  exact_mod_cast hflat

end TiltedIsing.Impl.Reference.GMT17Printed
