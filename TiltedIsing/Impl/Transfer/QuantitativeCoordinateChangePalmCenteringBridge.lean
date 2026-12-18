-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCentering
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmConditioning

import Mathlib.Tactic

/-!
# The Palm mean-profile centering bridge

Physical reroot invariance and the root slope identity determine the sitewise mean of the
reference height. Feeding that profile into the frozen `testPairing` gives its exact cellwise
centered-height expression (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The source Palm reference-height law has the affine sitewise mean profile, so the frozen
centered pairing is exactly the physical cellwise centered-height pairing. -/
theorem coordinateChangePalm_testPairing_cellwise
    (L : StationaryErgodicLozengeLaw) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ) :
    TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k f h =
      ∑' x : ℤ × ℤ,
        ((h x : ℝ) +
          (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) *
            (x.1 : ℝ) +
          (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) *
            (x.2 : ℝ)) *
          coordinateChangePhysicalHeightCellTestIntegral k f x := by
  let θ : Fin 2 → ℝ := fun i =>
    if i.val = 0 then lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2
    else lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2
  have hmean : ∀ x : ℤ × ℤ,
      (∫ g, (g x : ℝ) ∂coordinateChangePalmReferenceHeightMeasure L) =
        -(θ 0 * (x.1 : ℝ) + θ 1 * (x.2 : ℝ)) := by
    intro x
    have h := coordinateChangePalmReferenceHeight_sitewiseMeanProfile L x
    simpa [θ] using h
  exact coordinateChangePalm_testPairing_cellwise_of_meanProfile L k f h θ hmean

/-- The mean identity extends from lattice sites to the physical piecewise-constant field by
evaluating at the floor of each coordinate, exactly as in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem coordinateChangePalmReferenceHeight_floorMeanProfile
    (L : StationaryErgodicLozengeLaw) (u : ℝ × ℝ) :
    (∫ h, (h (⌊u.1⌋, ⌊u.2⌋) : ℝ)
      ∂coordinateChangePalmReferenceHeightMeasure L) =
      -((lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) *
          (⌊u.1⌋ : ℝ) +
        (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) *
          (⌊u.2⌋ : ℝ)) := by
  simpa using coordinateChangePalmReferenceHeight_sitewiseMeanProfile L
    (⌊u.1⌋, ⌊u.2⌋)

/-! ### HELPER Statement — Palm sitewise centering bridge

`coordinateChangePalm_testPairing_cellwise` states, verbatim:

```lean
theorem coordinateChangePalm_testPairing_cellwise
    (L : StationaryErgodicLozengeLaw) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ) :
    TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k f h =
      ∑' x : ℤ × ℤ,
        ((h x : ℝ) +
          (lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2) *
            (x.1 : ℝ) +
          (lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2) *
            (x.2 : ℝ)) *
          coordinateChangePhysicalHeightCellTestIntegral k f x
```

- Palm law and density slopes: `L`.
- Test scale and test function: `k` and `f`.
- Rooted height field: `h`.
- Frozen centered field pairing: the left side; the sitewise mean profile turns its summand into
  the physical centered height, giving the right side.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
- `coordinateChangePalmReferenceHeight_floorMeanProfile` states the corresponding mean identity
  for the piecewise-constant physical field `u ↦ φ(⌊u⌋)`.
-/

end TiltedIsing.Impl.Transfer

end
