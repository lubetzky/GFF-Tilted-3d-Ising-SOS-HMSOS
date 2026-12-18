-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
import Mathlib.Tactic

/-! # From the two top-shell readouts to the first normalized increment

The algebra below consumes only the limits of the fast quartic divided
by `v²` and the outgoing ratio divided by `v`. The positive integral is
a sufficient value of their signed combination.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

private theorem bareCoordinate_complex_tendsto_zero :
    Tendsto (fun a : ℝ => (bareCoordinate a : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun a : ℝ => (bareCoordinate a : ℂ) := by
    unfold bareCoordinate
    fun_prop
  simpa [bareCoordinate] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem bareCoordinate_ne_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (bareCoordinate a : ℂ) ≠ 0 := by
  intro he
  have h : bareCoordinate a = 0 := by exact_mod_cast he
  unfold bareCoordinate at h
  have he' : Real.exp a = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact ha (Real.exp_injective he')

private theorem eventually_bareCoordinate_ne_zero :
     ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), (bareCoordinate a : ℂ) ≠ 0 := by
  have hn : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), a ∈ ({0}ᶜ : Set ℝ) := self_mem_nhdsWithin
  exact hn.mono fun _ h => bareCoordinate_ne_zero_of_ne_zero h

private theorem topRatio_tendsto_zero_of_scaled_limit {t : ℂ}
    (ht : Tendsto (fun a : ℝ =>
      planeRatio (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 t)) :
    Tendsto (fun a : ℝ => planeRatio (planeFastContribution 0 (planeBare a)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hm := ht.mul bareCoordinate_complex_tendsto_zero
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_bareCoordinate_ne_zero] with a h
  exact div_mul_cancel₀ _ h

/-- The exact first-step numerator, divided by the square of the bare
quartic, has the expected normalized second-order limit whenever the
two scaled fast readouts have limits. -/
theorem planeTopScaledNumerator_tendsto_of_readout_limits {q t : ℂ}
    (hq : Tendsto (fun a : ℝ =>
      planeEll (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 q))
    (ht : Tendsto (fun a : ℝ =>
      planeRatio (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 t)) :
    Tendsto (fun a : ℝ =>
      let z := planeRatio (planeFastContribution 0 (planeBare a))
      (planeEll (planeFastContribution 0 (planeBare a)) -
        (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (q - 2 * t)) := by
  let z := fun a : ℝ => planeRatio (planeFastContribution 0 (planeBare a))
  have hz : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 0) := topRatio_tendsto_zero_of_scaled_limit ht
  have hm := hq.sub ((hz.const_add (2 : ℂ)).mul ht)
  rw [add_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_bareCoordinate_ne_zero] with a h
  dsimp only
  change planeEll (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ) ^ 2 -
    (2 + z a) * (z a / (bareCoordinate a : ℂ)) = _
  field_simp [h]
  ring

/-- The outgoing square divisor tends to one, so the signed combination
also gives the limit of the exact first increment divided by `v²`. -/
theorem planeTopScaledIncrement_tendsto_of_readout_limits {q t : ℂ}
    (hq : Tendsto (fun a : ℝ =>
      planeEll (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 q))
    (ht : Tendsto (fun a : ℝ =>
      planeRatio (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 t)) :
    Tendsto (fun a : ℝ =>
      let z := planeRatio (planeFastContribution 0 (planeBare a))
      ((planeEll (planeFastContribution 0 (planeBare a)) -
        (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / (1 + z) ^ 2) /
        (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (q - 2 * t)) := by
  have hz := ((topRatio_tendsto_zero_of_scaled_limit ht).const_add (1 : ℂ)).pow 2
  simp only [add_zero, one_pow] at hz
  have h := (planeTopScaledNumerator_tendsto_of_readout_limits hq ht).div hz one_ne_zero
  rw [div_one] at h
  refine h.congr fun a => ?_
  simp only [Pi.div_apply, div_div, mul_comm]

/-- A nonzero signed combination of the scaled fast readouts rules
out a zero first increment uniformly over trajectory witnesses on a
punctured interval. The hypotheses name the two limits and the
identification with the positive coefficient integral. -/
theorem HasPlaneTrajectory.first_ne_initial_of_top_coefficient {q t : ℂ}
    (hq : Tendsto (fun a : ℝ =>
      planeEll (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 q))
    (ht : Tendsto (fun a : ℝ =>
      planeRatio (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 t))
    (hcoeff : q - 2 * t = (planeTopIncrementIntegral : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPlaneTrajectory a w → w 1 ≠ w 0 := by
  have hne : q - 2 * t ≠ 0 := by
    rw [hcoeff]
    exact_mod_cast planeTopIncrementIntegral_pos.ne'
  have hnear := (planeTopScaledNumerator_tendsto_of_readout_limits hq ht).eventually_ne hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  refine ⟨r, hr, fun a ha har w hw hflat => ?_⟩
  have hmem : a ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ :=
    ⟨by simpa [Real.dist_eq] using har, abs_pos.mp ha⟩
  have hnumerator := hball hmem
  have hi := hw.first_increment
  dsimp only at hi
  rw [hflat, hw.initial, sub_self, eq_comm, div_eq_zero_iff] at hi
  rcases hi with hi | hi
  · exact hnumerator (by simp [hi])
  · obtain ⟨K, hK, hstep⟩ := hw
    have hz := planeRatio_output_of_steps (hstep 0) (hstep 1)
    rw [planeGroupedFastContribution_top, hK] at hz
    exact (pow_ne_zero 2 (hstep 1).dressing.1) (hz.symm ▸ hi)

end TiltedIsing.Impl.Reference.GMT17Native
