-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmRerootMeasure
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmRerootHeight

import Mathlib.MeasureTheory.Measure.Map

/-!
# Reroot invariance of the Palm reference-height law

The physical Palm law is invariant under rerooting at a physical site. Its pushforward to the
rooted reference-height field is therefore invariant under the height cocycle
`h(z) ↦ h(z+v)-h(v)` (§6.2.3 [`sec:hmsos-rooting`]; §6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

/-- Translation and recentering of an integer physical reference-height field. -/
def coordinateChangePalmReferenceHeightReroot (v : HexCoord)
    (h : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun z => h (z + v) - h v

theorem coordinateChangePalmReferenceHeightReroot_measurable (v : HexCoord) :
    Measurable (coordinateChangePalmReferenceHeightReroot v) := by
  apply measurable_pi_iff.mpr
  intro z
  exact (measurable_pi_apply (z + v)).sub (measurable_pi_apply v)

/-- The Palm restriction written on the subtype of rooted proper lifts and normalized by its
horizontal-face mass. -/
noncomputable def coordinateChangePalmNormalizedSubtypeMeasure
    (L : StationaryErgodicLozengeLaw) : Measure CoordinateChangePalmMatching :=
  (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹ •
    coordinateChangePalmSubtypeMeasure L

private theorem coordinateChangePalmReferenceHeightMapOnSubtype_measurable :
    Measurable (fun x : CoordinateChangePalmMatching =>
      coordinateChangePalmReferenceHeightField x.val) :=
  coordinateChangePalmReferenceHeightField_measurable.comp measurable_subtype_coe

/-- Mapping the normalized subtype Palm law through the rooted height map recovers the
source's Palm reference-height law. -/
theorem coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap
    (L : StationaryErgodicLozengeLaw) :
    coordinateChangePalmReferenceHeightMeasure L =
      Measure.map (fun x : CoordinateChangePalmMatching =>
        coordinateChangePalmReferenceHeightField x.val)
        (coordinateChangePalmNormalizedSubtypeMeasure L) := by
  rw [coordinateChangePalmReferenceHeightMeasure,
    coordinateChangePalmNormalizedSubtypeMeasure,
    Measure.map_smul _ coordinateChangePalmReferenceHeightMapOnSubtype_measurable.aemeasurable]
  have hmap :
      Measure.map (fun x : CoordinateChangePalmMatching =>
        coordinateChangePalmReferenceHeightField x.val)
        (coordinateChangePalmSubtypeMeasure L) =
      Measure.map coordinateChangePalmReferenceHeightField
        (L.measure.restrict physicalPalmSection) := by
    change Measure.map
        (coordinateChangePalmReferenceHeightField ∘ Subtype.val)
        (L.measure.comap Subtype.val) = _
    rw [← Measure.map_map coordinateChangePalmReferenceHeightField_measurable
      measurable_subtype_coe]
    rw [map_comap_subtype_coe physicalPalmSection_measurable]
  rw [hmap]

/-- The normalized subtype Palm measure inherits reroot invariance from its unnormalized
restriction. -/
private theorem coordinateChangePalmNormalizedSubtypeMeasure_rerootPreserving
    (L : StationaryErgodicLozengeLaw) (v : HexCoord) :
    MeasurePreserving (physicalPalmRerootAction v)
      (coordinateChangePalmNormalizedSubtypeMeasure L)
      (coordinateChangePalmNormalizedSubtypeMeasure L) := by
  have hbase := coordinateChangePalmReroot_measurePreserving L v
  let c : ENNReal := (ENNReal.ofReal (lozengeOrientationDensity L 2))⁻¹
  let ν := coordinateChangePalmSubtypeMeasure L
  refine ⟨(physicalPalmRerootAction v).measurable_toFun, ?_⟩
  change Measure.map (physicalPalmRerootAction v) (c • ν) = c • ν
  calc
    Measure.map (physicalPalmRerootAction v) (c • ν) =
        c • Measure.map (physicalPalmRerootAction v) ν :=
      Measure.map_smul c (physicalPalmRerootAction v).measurable_toFun.aemeasurable
    _ = c • ν := congrArg (fun μ : Measure CoordinateChangePalmMatching => c • μ)
      hbase.map_eq

private theorem coordinateChangePalmReferenceHeightReroot_commute
    (v : HexCoord) (x : CoordinateChangePalmMatching) :
    coordinateChangePalmReferenceHeightReroot v
        (coordinateChangePalmReferenceHeightField x.val) =
      coordinateChangePalmReferenceHeightField
        (physicalPalmRerootAction v x).val := by
  funext z
  rw [coordinateChangePalmReferenceHeightField_eq_reference x.val x.property]
  rw [coordinateChangePalmReferenceHeightField_eq_reference
    (physicalPalmRerootAction v x).val (physicalPalmRerootAction v x).property]
  exact (physicalPalmReferenceHeight_reroot_cocycle x.val v z x.property).symm

/-- The Palm reference-height law is invariant under physical rerooting, with the height
recentered by the exact cocycle. -/
theorem coordinateChangePalmReferenceHeightMeasure_reroot_invariant
    (L : StationaryErgodicLozengeLaw) (v : HexCoord) :
    Measure.map (coordinateChangePalmReferenceHeightReroot v)
        (coordinateChangePalmReferenceHeightMeasure L) =
      coordinateChangePalmReferenceHeightMeasure L := by
  let μ := coordinateChangePalmNormalizedSubtypeMeasure L
  let F : CoordinateChangePalmMatching → (ℤ × ℤ → ℤ) := fun x =>
    coordinateChangePalmReferenceHeightField x.val
  let T : (ℤ × ℤ → ℤ) → (ℤ × ℤ → ℤ) := coordinateChangePalmReferenceHeightReroot v
  have hF : Measurable F := coordinateChangePalmReferenceHeightMapOnSubtype_measurable
  have hT : Measurable T := coordinateChangePalmReferenceHeightReroot_measurable v
  have hcommute : T ∘ F = F ∘ physicalPalmRerootAction v := by
    funext x
    exact coordinateChangePalmReferenceHeightReroot_commute v x
  have hMP := coordinateChangePalmNormalizedSubtypeMeasure_rerootPreserving L v
  calc
    Measure.map T (coordinateChangePalmReferenceHeightMeasure L) =
        Measure.map T (Measure.map F μ) := by
          rw [coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap]
    _ = Measure.map (T ∘ F) μ := Measure.map_map hT hF
    _ = Measure.map (F ∘ physicalPalmRerootAction v) μ := by rw [hcommute]
    _ = Measure.map F (Measure.map (physicalPalmRerootAction v) μ) :=
      (Measure.map_map hF (physicalPalmRerootAction v).measurable_toFun).symm
    _ = Measure.map F μ := by rw [hMP.map_eq]
    _ = coordinateChangePalmReferenceHeightMeasure L :=
      (coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap L).symm

/-! ### HELPER Statement — Palm reference-height law reroot invariance

`coordinateChangePalmReroot_measurePreserving` proves invariance of the unnormalized Palm
restriction on the rooted proper-lift subtype. `coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap`
identifies its normalized image with the mapped physical reference-height law. The node below
then states the exact pushforward invariance under the source cocycle.

```lean
theorem coordinateChangePalmReferenceHeightMeasure_reroot_invariant
    (L : StationaryErgodicLozengeLaw) (v : HexCoord) :
    Measure.map (coordinateChangePalmReferenceHeightReroot v)
        (coordinateChangePalmReferenceHeightMeasure L) =
      coordinateChangePalmReferenceHeightMeasure L
```

- The stationary diagonal law and physical displacement are `L` and `v`.
- The map of the field is `h ↦ (z ↦ h(z+v)-h(v))`, the reroot cocycle.
- The conclusion is equality of the Palm reference-height law with its rerooted pushforward.
- Source: §6.2.3 [`sec:hmsos-rooting`]; §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
