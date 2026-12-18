-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Extracting a low-order term from a rooted top-shell sum

The readout can be grouped jointly by its spatial probe, the number
of vertices, and the Wick datum. The exact monomial powers let a
summable bound on this grouped family at one positive comparison
radius control the punctured small-coupling limit.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

/-- One rooted readout probe, insertion count, and grouped Wick datum. -/
abbrev PlaneTopReadoutDatum (ι : Type*) (m : ℕ) :=
  ι × (Σ s : ℕ, PlaneWickDatum (s + 1) m)

/-- Coupling-independent coefficient of a rooted grouped datum. -/
noncomputable def planeTopReadoutDatumCoeff {ι : Type*} {m : ℕ}
    (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ)
    (i : PlaneTopReadoutDatum ι m) : ℂ :=
  weight i.1 * ((i.2.1 + 1).factorial : ℂ)⁻¹ *
    planeWickTerm (planeCovariance 0 0) planeBareUnit (leg i.1) i.2.2

private theorem topWeightedDatum_tsum_eq_of_summable {ι : Type*} {m : ℕ}
    (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (a : ℝ)
    (h : Summable (fun i : PlaneTopReadoutDatum ι m =>
      (bareCoordinate a : ℂ) ^ planeWickBarePower i.2.2 *
        planeTopReadoutDatumCoeff leg weight i)) :
    (∑' i, (bareCoordinate a : ℂ) ^ planeWickBarePower i.2.2 *
      planeTopReadoutDatumCoeff leg weight i) =
      ∑' x, weight x * planeFastContribution 0 (planeBare a) m (leg x) := by
  rw [h.tsum_prod]
  apply tsum_congr
  intro x
  rw [(h.prod_factor x).tsum_sigma, planeFastContribution, ← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [planeRawConnectedOrder, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro D
  rw [planeTopWickTerm_factor, planeTopReadoutDatumCoeff]
  ring

/-- The order-`k` coefficient of a weighted top-shell readout is
the sum of the grouped data of bare power exactly `k`, assuming
the joint summable majorant and absence of lower powers. -/
theorem planeTopWeightedReadout_tendsto_of_majorant {ι : Type*} {m : ℕ}
    (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ i : PlaneTopReadoutDatum ι m,
      planeWickBarePower i.2.2 < k → planeTopReadoutDatumCoeff leg weight i = 0)
    (hmajor : Summable (fun i : PlaneTopReadoutDatum ι m =>
      ρ ^ (planeWickBarePower i.2.2 - k) * ‖planeTopReadoutDatumCoeff leg weight i‖)) :
    Tendsto (fun a : ℝ =>
      (∑' x, weight x * planeFastContribution 0 (planeBare a) m (leg x)) /
        (bareCoordinate a : ℂ) ^ k)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑' i : PlaneTopReadoutDatum ι m, if planeWickBarePower i.2.2 = k then
        planeTopReadoutDatumCoeff leg weight i else 0)) := by
  let v (a : ℝ) := (bareCoordinate a : ℂ)
  let p (i : PlaneTopReadoutDatum ι m) := planeWickBarePower i.2.2
  let c := planeTopReadoutDatumCoeff leg weight
  have hv : Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous v := by unfold v bareCoordinate; fun_prop
    simpa [v, bareCoordinate] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), a ≠ 0 := self_mem_nhdsWithin
  have hvne : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), v a ≠ 0 := by
    filter_upwards [ha] with a ha
    intro hz
    have h : bareCoordinate a = 0 := by exact_mod_cast (show (bareCoordinate a : ℂ) = 0 from hz)
    unfold bareCoordinate at h
    exact ha (Real.exp_injective (by rw [Real.exp_zero]; linarith))
  refine (planeTopMonomialSum_tendsto_of_majorant hv hvne p c k hρ hzero hmajor).congr' ?_
  have hnear : ∀ᶠ a in 𝓝[≠] (0 : ℝ), ‖v a‖ < ρ :=
    hv.norm.eventually (gt_mem_nhds (by simpa using hρ))
  filter_upwards [hnear] with a ha
  congr 1
  apply topWeightedDatum_tsum_eq_of_summable leg weight a
  apply Summable.of_norm
  refine (hmajor.mul_left (ρ ^ k)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro i
  change ‖v a ^ p i * c i‖ ≤ ρ ^ k * (ρ ^ (p i - k) * ‖c i‖)
  by_cases hi : p i < k
  · have hz : c i = 0 := hzero i hi
    simp [hz]
  · rw [norm_mul, norm_pow, ← mul_assoc, ← pow_add,
      show k + (p i - k) = p i by omega]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha.le _) (norm_nonneg _)

end TiltedIsing.Impl.Reference.GMT17Native
