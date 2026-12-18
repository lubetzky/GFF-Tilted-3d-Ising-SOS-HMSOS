-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectionLimit
import TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exhausting the plane side of the first-step period comparison

The spatial restriction is on the union of the incoming slots, as
in the clipped finite-torus calculation. The common bare radius
comes from the two rooted probe majorants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

/-- The diameter of all incoming sites of a rooted contraction
datum, including the contracted slots. -/
noncomputable def planeTopInputDiameter {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) : ℝ :=
  Metric.diam (Set.range (fun b : PlaneSlot D.degree => realPosition (planeDatumLeg D w b).1))

/-- The signed fast order restricted to all insertions fitting inside
the same diameter bound as in the finite clipped readout. -/
noncomputable def planeTopClippedProbeOrder {ι : Type*} {m : ℕ}
    (a : ℝ) (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ) (d : ℝ) : ℂ :=
  ∑' i : ι × PlaneWickDatum (s + 1) m, if planeTopInputDiameter i.2 (probe i.1) < d then
    planeTopWeightedWickDatum a probe weight s i else 0

private theorem planeTopWickProbeFiber (a : ℝ) {ι : Type*} {m : ℕ}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ) (x : ι) :
    (∑' D, planeTopWeightedWickDatum a probe weight s (x, D)) =
      weight x * planeRawConnectedOrder 0 (planeBare a) s m (probe x) := by
  simp only [planeTopWeightedWickDatum, planeRawConnectedOrder, tsum_mul_left, mul_assoc]

/-- The full signed sum does arise by expanding the diameter window,
provided the actual rooted fast-order summands are summable. -/
theorem planeTopClippedProbeOrder_tendsto_of_summable (a : ℝ) {ι : Type*} {m : ℕ}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ)
    (h : Summable (planeTopWeightedWickDatum a probe weight s)) :
    Tendsto (planeTopClippedProbeOrder a probe weight s) atTop
      (𝓝 (∑' x, weight x * planeRawConnectedOrder 0 (planeBare a) s m (probe x))) := by
  let f := planeTopWeightedWickDatum a probe weight s
  have hlim : Tendsto (planeTopClippedProbeOrder a probe weight s) atTop (𝓝 (∑' i, f i)) := by
    apply tendsto_tsum_of_dominated_convergence h.norm
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (planeTopInputDiameter i.2 (probe i.1))] with d hd
      exact (ite_eq_left hd).symm
    · exact Eventually.of_forall fun d i => by
        split_ifs <;> simp [norm_nonneg]
  rw [h.tsum_prod, tsum_congr (planeTopWickProbeFiber a probe weight s)] at hlim
  exact hlim

private theorem planeTopWeightedWickDatum_summable_of_majorant {ι : Type*} {m : ℕ}
    (a : ℝ) {ρ : ℝ} (ha : |bareCoordinate a| ≤ ρ)
    (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (k s : ℕ)
    (hzero : ∀ i : PlaneTopReadoutDatum ι m, planeWickBarePower i.2.2 < k →
      planeTopReadoutDatumCoeff probe weight i = 0)
    (h : Summable (fun i : PlaneTopReadoutDatum ι m =>
      ρ ^ (planeWickBarePower i.2.2 - k) * ‖planeTopReadoutDatumCoeff probe weight i‖)) :
    Summable (planeTopWeightedWickDatum a probe weight s) := by
  let E (i : ι × PlaneWickDatum (s + 1) m) : PlaneTopReadoutDatum ι m := (i.1, ⟨s, i.2⟩)
  have hE : Function.Injective E := by
    rintro ⟨i, D⟩ ⟨j, F⟩ he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    cases (Sigma.mk.inj he).2
    rfl
  apply Summable.of_norm
  refine ((h.comp_injective hE).mul_left (ρ ^ k)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro i
  let p := planeWickBarePower i.2
  let c := planeTopReadoutDatumCoeff probe weight (E i)
  have hf : planeTopWeightedWickDatum a probe weight s i = (bareCoordinate a : ℂ) ^ p * c := by
    rw [planeTopWeightedWickDatum, planeTopWickTerm_factor]
    dsimp only [c, E, p, planeTopReadoutDatumCoeff]
    ring
  change ‖planeTopWeightedWickDatum a probe weight s i‖ ≤ ρ ^ k * (ρ ^ (p - k) * ‖c‖)
  rw [hf]
  by_cases hp : p < k
  · have hc : c = 0 := hzero (E i) hp
    simp [hc]
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← pow_add,
      show k + (p - k) = p by omega]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (norm_nonneg _)

private theorem planeTopClippedQuartic_tendsto_of_majorant (a : ℝ) {ρ : ℝ}
    (ha : |bareCoordinate a| ≤ ρ) (s : ℕ)
    (hQ : Summable (fun i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1 =>
      ρ ^ (planeWickBarePower i.2.2 - 2) *
        ‖planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i‖)) :
    Tendsto (planeTopClippedProbeOrder (m := 1) a planeTopQuarticProbe planeTopQuarticWeight s)
      atTop (𝓝 (∑' x, planeTopQuarticWeight x *
        planeRawConnectedOrder 0 (planeBare a) s 1 (planeTopQuarticProbe x))) := by
  have hq : Summable (planeTopWeightedWickDatum (m := 1)
      a planeTopQuarticProbe planeTopQuarticWeight s) :=
    planeTopWeightedWickDatum_summable_of_majorant (m := 1) a ha
      planeTopQuarticProbe planeTopQuarticWeight 2 s planeTopQuarticProbe_zero_of_lt hQ
  exact planeTopClippedProbeOrder_tendsto_of_summable (m := 1)
    a planeTopQuarticProbe planeTopQuarticWeight s hq

private theorem planeTopClippedKinetic_tendsto_of_majorant (a : ℝ) {ρ : ℝ}
    (ha : |bareCoordinate a| ≤ ρ) (s : ℕ)
    (hK : Summable (fun i : PlaneTopReadoutDatum Position 0 =>
      ρ ^ (planeWickBarePower i.2.2 - 1) *
        ‖planeTopReadoutDatumCoeff planeTopKineticProbe planeTopKineticWeight i‖)) :
    Tendsto (planeTopClippedProbeOrder (m := 0) a planeTopKineticProbe planeTopKineticWeight s)
      atTop (𝓝 (planeRatio (planeRawConnectedOrder 0 (planeBare a) s))) := by
  have hk := planeTopWeightedWickDatum_summable_of_majorant (m := 0) a ha
    planeTopKineticProbe planeTopKineticWeight 1 s planeTopKineticProbe_zero_of_lt hK
  rw [planeRatio_eq_topProbe]
  exact planeTopClippedProbeOrder_tendsto_of_summable (m := 0)
    a planeTopKineticProbe planeTopKineticWeight s hk

/-- On a common interval in the bare coordinate, the plane clipped
quartic and kinetic fast orders tend to their exact signed readouts. -/
theorem planeTopClippedFastPair_tendsto :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a : ℝ, |bareCoordinate a| < ρ → ∀ s : ℕ,
      Tendsto (fun d : ℝ =>
        (planeTopClippedProbeOrder (m := 1) a planeTopQuarticProbe planeTopQuarticWeight s d,
          planeTopClippedProbeOrder (m := 0) a planeTopKineticProbe planeTopKineticWeight s d)) atTop
        (𝓝 ((∑' x, planeTopQuarticWeight x *
            planeRawConnectedOrder 0 (planeBare a) s 1 (planeTopQuarticProbe x)),
          planeRatio (planeRawConnectedOrder 0 (planeBare a) s))) := by
  obtain ⟨ρ, hρ, hK, hQ⟩ := planeTopReadouts_has_summable_majorants
  refine ⟨ρ, hρ, fun a ha s => ?_⟩
  exact (planeTopClippedQuartic_tendsto_of_majorant a ha.le s hQ).prodMk_nhds
    (planeTopClippedKinetic_tendsto_of_majorant a ha.le s hK)

private theorem topBareKernel_eventually_eq (v : ℝ) (hv : v < 32) (m : ℕ)
    (w : Fin (2 * (m + 1)) → Leg) :
    ∀ᶠ n : ℕ in atTop, phaseStrippedKernel n (barePotential n v) w =
      planeBare (plaquetteParameter v) m w := by
  rcases m with _ | _ | m
  · exact Eventually.of_forall fun n => phaseStrippedKernel_bare_two n v w
  · simpa only [planeBare, bareCoordinate_plaquetteParameter hv] using
      bareQuarticKernel_eventually_eq_plane v w
  · simpa only [planeBare, bareCoordinate_plaquetteParameter hv] using
      bareHigherKernel_eventually_eq_plane v (m + 3) (by omega) 0 w

/-- At a fixed rooted datum the actual regulated bare coefficients and
the finite covariance give the same signed term in the period limit.
This retains the ordered fast slots and external factorial. -/
theorem topRegulatedWickTerm_tendsto_plane {s m : ℕ} (v : ℝ) (hv : v < 32)
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) :
    Tendsto (fun n : ℕ =>
      planeWickTerm (finiteCovariance n 0 0)
        (fun _ w' => phaseStrippedKernel n (barePotential n v) w') w D) atTop
      (𝓝 (planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D)) := by
  let A := planeBare (plaquetteParameter v)
  have hvertex (i : Fin s) : ∀ᶠ n : ℕ in atTop,
      phaseStrippedKernel n (barePotential n v) (fun b => planeDatumLeg D w ⟨i, b⟩) =
      A (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) :=
    topBareKernel_eventually_eq v hv _ _
  have hsame : ∀ᶠ n : ℕ in atTop,
      planeWickTerm (finiteCovariance n 0 0)
        (fun _ w' => phaseStrippedKernel n (barePotential n v) w') w D =
      planeWickTerm (finiteCovariance n 0 0) A w D := by
    filter_upwards [eventually_all.mpr hvertex] with n hn
    simp only [planeWickTerm, hn]
  have hlim : Tendsto (fun n => planeWickTerm (finiteCovariance n 0 0) A w D) atTop
      (𝓝 (planeWickTerm (planeCovariance 0 0) A w D)) := by
    by_cases h : (planeInternalSlots D).isEmpty = true
    · simp only [planeWickTerm, h, ite_true]
      exact tendsto_const_nhds
    · simp only [planeWickTerm, ite_eq_right h]
      exact ((planeConnectedPfaffian_top_tendsto D w).const_mul _).mul_const _
  exact hlim.congr' (hsame.mono fun _ hn => hn.symm)

end TiltedIsing.Impl.Reference.GMT17Native
