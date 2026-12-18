-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSupportNode

/-!
# The simultaneous support-success core

The support theorem gives a single event controlling the whole bounded `C¹` family. Intersecting
it with the physical Palm section makes the source's `Good` core explicit without changing its
conditional mass (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge

/-- The Palm section intersected with the shared support and sup-error success event. -/
def coordinateChangeSupportGoodCore
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k Ctest Cloc ε : ℝ) : Set PlaneHoneycombMatching :=
  physicalPalmSection ∩ coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε

/-- The explicit `Good` core has the same conditional Palm mass as the support-success event. -/
theorem coordinateChangeSupportGoodCore_mass_eq
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k Ctest Cloc ε : ℝ) :
    ((L.measure.restrict physicalPalmSection).real
      (coordinateChangeSupportGoodCore L K k Ctest Cloc ε)) =
      ((L.measure.restrict physicalPalmSection).real
        (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε)) := by
  let μ := L.measure.restrict physicalPalmSection
  have hleft : μ (coordinateChangeSupportGoodCore L K k Ctest Cloc ε) =
      L.measure (physicalPalmSection ∩
        coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε) := by
    dsimp [μ, coordinateChangeSupportGoodCore]
    rw [Measure.restrict_apply' physicalPalmSection_measurable]
    congr 1
    ext M
    simp [and_assoc, and_left_comm, and_comm]
  have hright : μ (coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε) =
      L.measure (physicalPalmSection ∩
        coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε) := by
    dsimp [μ]
    rw [Measure.restrict_apply' physicalPalmSection_measurable]
    simp [Set.inter_comm]
  simp only [Measure.real]
  rw [hleft, hright]

/-- Every point of the explicit `Good` core is in the physical Palm section and obeys the
simultaneous support-error estimate. -/
theorem coordinateChangeSupportGoodCore_subset
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint)
    (k Ctest Cloc ε : ℝ) :
    coordinateChangeSupportGoodCore L K k Ctest Cloc ε ⊆
      physicalPalmSection ∩ coordinateChangeSupportSuccessEvent L K k Ctest Cloc ε :=
  Set.Subset.rfl

/-- The explicit `Good` core inherits the high-probability limit in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem coordinateChangeSupportGoodCore_tendsto_mass
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun k : ℝ => ((L.measure.restrict physicalPalmSection).real
          (coordinateChangeSupportGoodCore L K k Ctest Cloc ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  obtain ⟨Cloc, hCloc, hsuccess⟩ := st_cc_support L hvar K hK Ctest hCtest
  refine ⟨Cloc, hCloc, ?_⟩
  intro ε hε
  simpa only [coordinateChangeSupportGoodCore_mass_eq] using hsuccess ε hε

/-! ### Statement — the explicit `Good` core

`coordinateChangeSupportGoodCore_tendsto_mass` states, verbatim:

```lean
theorem coordinateChangeSupportGoodCore_tendsto_mass
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K)
    (Ctest : ℝ) (hCtest : 0 < Ctest) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun k : ℝ => ((L.measure.restrict physicalPalmSection).real
          (coordinateChangeSupportGoodCore L K k Ctest Cloc ε)) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1)
```

- The physical limiting law and its exact variance helper are `L` and `hvar`.
- The fixed compact set and uniform test bound are `K`, `hK`, `Ctest`, and `hCtest`.
- `coordinateChangeSupportGoodCore` is explicitly the Palm section intersected with the common
  localization and sup-error success event.
- Its conditional mass limit is inherited from `st_cc_support`; the core and success event have
  identical mass under the restricted Palm measure.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
