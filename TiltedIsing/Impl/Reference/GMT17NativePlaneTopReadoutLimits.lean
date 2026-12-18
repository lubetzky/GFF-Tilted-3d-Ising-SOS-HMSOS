-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import Mathlib.Tactic

/-! # Leading coefficients of the bare plane readouts

On the top shell, the rooted series are absolutely summable together.
The normalized limits select precisely the data of bare powers one
and two.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

/-- The linear coefficient in the signed bare top-shell ratio. -/
noncomputable def planeTopLinearRatioCoeff : ℂ :=
  ∑' i : PlaneTopReadoutDatum Position 0, if planeWickBarePower i.2.2 = 1 then
    planeTopReadoutDatumCoeff planeTopKineticProbe planeTopKineticWeight i else 0

/-- The quadratic coefficient in the fast bare top-shell quartic. -/
noncomputable def planeTopQuadraticEllCoeff : ℂ :=
  ∑' i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1, if planeWickBarePower i.2.2 = 2 then
    planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i else 0

private theorem planeTopQuarticProbe_summable_of_majorant (a ρ : ℝ) (hρ : 0 < ρ)
    (ha : |bareCoordinate a| ≤ ρ)
    (hm : Summable (fun i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1 =>
      ρ ^ (planeWickBarePower i.2.2 - 2) *
        ‖planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i‖)) :
    Summable (fun i : PlaneTopQuarticProbe =>
      planeTopQuarticWeight i * planeFastContribution 0 (planeBare a) 1 (planeTopQuarticProbe i)) := by
  let f (i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1) :=
    (bareCoordinate a : ℂ) ^ planeWickBarePower i.2.2 *
      planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i
  have hn : Summable (fun i => ‖f i‖) := by
    refine (hm.mul_left (ρ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro i
    by_cases hi : planeWickBarePower i.2.2 < 2
    · simp [f, planeTopQuarticProbe_zero_of_lt i hi]
    · dsimp only [f]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← pow_add,
        show 2 + (planeWickBarePower i.2.2 - 2) = planeWickBarePower i.2.2 by omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (norm_nonneg _)
  have hrow (x : PlaneTopQuarticProbe) :
      (∑' i, f (x, i)) = planeTopQuarticWeight x *
        planeFastContribution 0 (planeBare a) 1 (planeTopQuarticProbe x) := by
    rw [((hn.of_norm).prod_factor x).tsum_sigma, planeFastContribution, ← tsum_mul_left]
    apply tsum_congr
    intro s
    rw [planeRawConnectedOrder, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro D
    dsimp only [f]
    rw [planeTopWickTerm_factor, planeTopReadoutDatumCoeff]
    ring
  apply Summable.of_norm
  have hg : Summable (fun x : PlaneTopQuarticProbe => ∑' i, ‖f (x, i)‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hn).2
  refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  rw [← hrow x]
  exact norm_tsum_le_tsum_norm (hn.prod_factor x)

/-- The actual signed kinetic ratio has the bare linear coefficient. -/
theorem planeTopNormalizedRatio_tendsto :
    Tendsto (fun a : ℝ =>
      planeRatio (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 planeTopLinearRatioCoeff) := by
  obtain ⟨ρ, hρ, hmajor, _⟩ := planeTopReadouts_has_summable_majorants
  have h := planeTopWeightedReadout_tendsto_of_majorant (ι := Position) (m := 0)
    planeTopKineticProbe planeTopKineticWeight 1 hρ planeTopKineticProbe_zero_of_lt hmajor
  rw [← planeTopLinearRatioCoeff] at h
  refine h.congr' (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [planeRatio_eq_topProbe, pow_one]

/-- The actual fast quartic has the bare quadratic coefficient. -/
theorem planeTopNormalizedEll_tendsto :
    Tendsto (fun a : ℝ =>
      planeEll (planeFastContribution 0 (planeBare a)) / (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 planeTopQuadraticEllCoeff) := by
  obtain ⟨ρ, hρ, _, hmajor⟩ := planeTopReadouts_has_summable_majorants
  have hne : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), |bareCoordinate a| < ρ := by
    have hc : Continuous (fun a : ℝ => |bareCoordinate a|) := by
      unfold bareCoordinate
      fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [bareCoordinate] using hρ))
  have h := planeTopWeightedReadout_tendsto_of_majorant (ι := PlaneTopQuarticProbe) (m := 1)
    planeTopQuarticProbe planeTopQuarticWeight 2 hρ planeTopQuarticProbe_zero_of_lt hmajor
  rw [← planeTopQuadraticEllCoeff] at h
  refine h.congr' ?_
  filter_upwards [hne] with a ha
  rw [planeEll_eq_topProbe_of_summable _ (planeTopQuarticProbe_summable_of_majorant a ρ hρ ha.le hmajor)]

end TiltedIsing.Impl.Reference.GMT17Native
