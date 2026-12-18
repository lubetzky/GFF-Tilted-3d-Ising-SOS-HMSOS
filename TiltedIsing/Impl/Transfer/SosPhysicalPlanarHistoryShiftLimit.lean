-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCodeAction
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly

/-! # Passing the spatial SOS action through successful finite charts -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

/-- A disappearing discrepancy on each finite cylinder suffices to
pass stationarity from the exact periodic observation to the spatial
action on the joint limit. The discrepancy may come from bad charts. -/
theorem sosHistoryJoint_stationary_of_windowDifference
    {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint) (n a b : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : SosHistoryLocalTV β hβ o n a b Q) (u : HexCoord)
    (herror : ∀ I : Finset SosHistoryJointIndex, ∀ y : ∀ i : I, SosHistoryJointValue i.val,
      let C := I.restrict ⁻¹' ({y} : Set (∀ i : I, SosHistoryJointValue i.val))
      Tendsto (fun k =>
        let P := (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o :
          Measure SosHistoryJointRecord)
        |P.real (sosHistoryJointSpatialShift u ⁻¹' C) - P.real C|) atTop (𝓝 0)) :
    MeasurePreserving (sosHistoryJointSpatialShift u) (Q : Measure SosHistoryJointRecord) Q := by
  let τ := sosHistoryJointSpatialShift u
  have hτ := sosHistoryJointSpatialShift_continuous u
  refine ⟨hτ.measurable, ?_⟩
  let P (k : ℕ) := sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o
  have hweak : Tendsto P atTop (𝓝 Q) := sosHistoryCode_tendsto_of_cylinderTV hQ
  have hreal (C : Set SosHistoryJointRecord) (hC : IsClopen C) :
      Tendsto (fun k => (P k : Measure SosHistoryJointRecord).real C)
        atTop (𝓝 ((Q : Measure SosHistoryJointRecord).real C)) := by
    have h := ENNReal.tendsto_coe.mpr
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak hC)
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  let p (I : Finset SosHistoryJointIndex) :=
    (Q : Measure SosHistoryJointRecord).map I.restrict
  let : ∀ I, IsFiniteMeasure (p I) := fun _ => inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  refine IsProjectiveLimit.unique (P := p) ?_ ?_
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hτ.measurable]
    apply Measure.ext_of_singleton
    intro y
    let C : Set SosHistoryJointRecord := I.restrict ⁻¹' {y}
    have hC : IsClopen C := (isClopen_discrete _).preimage
      (continuous_pi (fun i : I => continuous_apply i.val))
    have ht := ((hreal (τ ⁻¹' C) (hC.preimage hτ)).sub (hreal C hC)).abs
    have he := tendsto_nhds_unique ht (herror I y)
    have hrealEq : (Q : Measure SosHistoryJointRecord).real (τ ⁻¹' C) =
        (Q : Measure SosHistoryJointRecord).real C :=
      sub_eq_zero.mp (abs_eq_zero.mp he)
    change ((Q : Measure SosHistoryJointRecord).map (I.restrict ∘ τ)) {y} = _
    rw [Measure.map_apply ((Finset.measurable_restrict I).comp hτ.measurable)
      (measurableSet_singleton y), show p I = (Q : Measure SosHistoryJointRecord).map I.restrict from rfl,
      Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton y)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hrealEq
  · exact fun _ => rfl

end
end TiltedIsing.Impl.Transfer
end
