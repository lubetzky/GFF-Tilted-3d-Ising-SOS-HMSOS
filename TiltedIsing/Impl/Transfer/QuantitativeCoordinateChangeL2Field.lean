-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmTranslation
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMomentInterpolation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

import Mathlib.MeasureTheory.Measure.Map

/-!
# The diagonal height as an `L²` field

The `L²` realization of `g(t)` and its translation cocycle, which are the analytic inputs for
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge

private theorem coordinateChangeLiftShift_measurable (z : HexCoord) :
    Measurable (liftShift z) := by
  have hpi : Measurable (fun M : Dimers.PlaneHoneycombMatching =>
      fun v : HexVertex => M.val (translateHex (-(-z)) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (translateHex (-(-z)) v)).comp measurable_subtype_coe
  unfold liftShift translatePlaneMatching
  exact hpi.subtype_mk

/-- Integer diagonal translations preserve the stationary law, in the canonical-lift
translation convention. -/
theorem coordinateChangeLiftShift_measurePreserving
    (L : StationaryErgodicLozengeLaw) (z : HexCoord) :
    MeasurePreserving (liftShift z) L.measure L.measure := by
  refine ⟨coordinateChangeLiftShift_measurable z, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (coordinateChangeLiftShift_measurable z) hA]
  exact L.stationary_set z A hA

/-- The canonical centered height `M ↦ g(M,t)` is square integrable under the stationary law.
This uses the deterministic lift Lipschitz bound for finiteness. -/
theorem coordinateChangeG_memLp
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    MemLp (fun M : Dimers.PlaneHoneycombMatching => quantitativeCoordinateChangeG L M t)
      2 L.measure := by
  have hmeas : AEStronglyMeasurable
      (fun M : Dimers.PlaneHoneycombMatching => quantitativeCoordinateChangeG L M t) L.measure := by
    have hG : Measurable (fun M : Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M t) := by
      unfold quantitativeCoordinateChangeG
      exact ((diagonalLiftHeight_measurable t).add
        (measurable_const : Measurable fun _ : Dimers.PlaneHoneycombMatching =>
          lozengeOrientationDensity L 0 * t.1)).add
        (measurable_const : Measurable fun _ : Dimers.PlaneHoneycombMatching =>
          lozengeOrientationDensity L 1 * t.2)
    exact hG.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  simpa [Real.norm_eq_abs] using coordinateChangeG_square_integrable L t

/-- The random variable `M ↦ g(M,t)` represented in `L²(L.measure)`. -/
noncomputable def coordinateChangeG_L2
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    Lp ℝ 2 L.measure :=
  (coordinateChangeG_memLp L t).toLp _

@[simp]
theorem coeFn_coordinateChangeG_L2
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    coordinateChangeG_L2 L t =ᵐ[L.measure]
      fun M => quantitativeCoordinateChangeG L M t := by
  exact (coordinateChangeG_memLp L t).coeFn_toLp

/-- The canonical `L²` height field obeys the exact integer-translation cocycle. -/
theorem coordinateChangeG_L2_liftShift
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) (z : HexCoord) :
    Lp.compMeasurePreserving (liftShift z)
        (coordinateChangeLiftShift_measurePreserving L z) (coordinateChangeG_L2 L t) =
      coordinateChangeG_L2 L (t + diagonalPointOfHexCoord z) -
        coordinateChangeG_L2 L (diagonalPointOfHexCoord z) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  apply Lp.ext
  let hMP := coordinateChangeLiftShift_measurePreserving L z
  have hcomp : Lp.compMeasurePreserving (liftShift z) hMP
      (coordinateChangeG_L2 L t) =ᵐ[L.measure]
        fun M => quantitativeCoordinateChangeG L (liftShift z M) t := by
    have hcoe := Lp.coeFn_compMeasurePreserving (coordinateChangeG_L2 L t) hMP
    have hshift := hMP.quasiMeasurePreserving.ae_eq_comp
      (coeFn_coordinateChangeG_L2 L t)
    filter_upwards [hcoe, hshift] with M hc hs
    exact hc.trans hs
  filter_upwards [hcomp,
    coeFn_coordinateChangeG_L2 L (t + diagonalPointOfHexCoord z),
    coeFn_coordinateChangeG_L2 L (diagonalPointOfHexCoord z),
    Lp.coeFn_sub (coordinateChangeG_L2 L (t + diagonalPointOfHexCoord z))
      (coordinateChangeG_L2 L (diagonalPointOfHexCoord z))] with M hcomp hsum hz hsub
  calc
    _ = quantitativeCoordinateChangeG L (liftShift z M) t := hcomp
    _ = quantitativeCoordinateChangeG L M (t + diagonalPointOfHexCoord z) -
          quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) :=
      quantitativeCoordinateChangeG_liftShift L M t z
    _ = _ := by
      exact (hsub.trans (congrArg₂ (fun x y : ℝ => x - y) hsum hz)).symm

/-- The `L²` height field is Lipschitz in its real diagonal coordinate. The bound is uniform in
the matching because the canonical stepped lift has a deterministic Lipschitz constant. -/
theorem coordinateChangeG_L2_lipschitz
    (L : StationaryErgodicLozengeLaw) (t s : DiagonalPoint) :
    ‖coordinateChangeG_L2 L t - coordinateChangeG_L2 L s‖ ≤
      (15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (t - s) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let C : ℝ := 15 + |lozengeOrientationDensity L 0| +
    |lozengeOrientationDensity L 1|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (M : Dimers.PlaneHoneycombMatching) :
      |quantitativeCoordinateChangeG L M t - quantitativeCoordinateChangeG L M s| ≤
        C * coordinateLength (t - s) := by
    have hheight := coordinateChange_diagonalHeight_lipschitz M t s
    have hdist := (periodDistance_comparison true t s).2
    have hlinear :
        |lozengeOrientationDensity L 0 * (t.1 - s.1) +
          lozengeOrientationDensity L 1 * (t.2 - s.2)| ≤
        |lozengeOrientationDensity L 0| * |t.1 - s.1| +
          |lozengeOrientationDensity L 1| * |t.2 - s.2| := by
      calc
        _ ≤ |lozengeOrientationDensity L 0 * (t.1 - s.1)| +
            |lozengeOrientationDensity L 1 * (t.2 - s.2)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hlinear' :
        |lozengeOrientationDensity L 0 * (t.1 - s.1) +
          lozengeOrientationDensity L 1 * (t.2 - s.2)| ≤
        (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
          coordinateLength (t - s) := by
      change |lozengeOrientationDensity L 0 * (t.1 - s.1) +
          lozengeOrientationDensity L 1 * (t.2 - s.2)| ≤
        (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
          (|t.1 - s.1| + |t.2 - s.2|)
      calc
        _ ≤ |lozengeOrientationDensity L 0| * |t.1 - s.1| +
            |lozengeOrientationDensity L 1| * |t.2 - s.2| := hlinear
        _ ≤ |lozengeOrientationDensity L 0| *
              (|t.1 - s.1| + |t.2 - s.2|) +
            |lozengeOrientationDensity L 1| *
              (|t.1 - s.1| + |t.2 - s.2|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (abs_nonneg (t.2 - s.2)))
              (abs_nonneg (lozengeOrientationDensity L 0))
          · exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (abs_nonneg (t.1 - s.1)))
              (abs_nonneg (lozengeOrientationDensity L 1))
        _ = _ := by ring
    have hheight' :
        |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤
          15 * coordinateLength (t - s) := by
      exact hheight.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
    have hdiff :
        quantitativeCoordinateChangeG L M t - quantitativeCoordinateChangeG L M s =
          (diagonalLiftHeight M t - diagonalLiftHeight M s) +
            (lozengeOrientationDensity L 0 * (t.1 - s.1) +
              lozengeOrientationDensity L 1 * (t.2 - s.2)) := by
      unfold quantitativeCoordinateChangeG
      ring
    rw [hdiff]
    calc
      _ ≤ |diagonalLiftHeight M t - diagonalLiftHeight M s| +
          |lozengeOrientationDensity L 0 * (t.1 - s.1) +
            lozengeOrientationDensity L 1 * (t.2 - s.2)| := abs_add_le _ _
      _ ≤ 15 * coordinateLength (t - s) +
          (|lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
            coordinateLength (t - s) := add_le_add hheight' hlinear'
      _ = C * coordinateLength (t - s) := by dsimp [C]; ring
  let d := coordinateChangeG_L2 L t - coordinateChangeG_L2 L s
  have hd : ∀ᵐ M ∂L.measure, ‖d M‖ ≤ C * coordinateLength (t - s) := by
    filter_upwards [Lp.coeFn_sub (coordinateChangeG_L2 L t) (coordinateChangeG_L2 L s),
      coeFn_coordinateChangeG_L2 L t, coeFn_coordinateChangeG_L2 L s] with M hsub ht hs
    change |(coordinateChangeG_L2 L t - coordinateChangeG_L2 L s) M| ≤ _
    rw [hsub]
    simp only [Pi.sub_apply, ht, hs]
    exact hpoint M
  have hnorm := Lp.norm_le_of_ae_bound
    (mul_nonneg hC (by unfold coordinateLength; positivity)) hd
  have hmass : MeasureTheory.measureUnivNNReal L.measure = 1 := by
    simp [MeasureTheory.measureUnivNNReal]
  simpa [d, C, hmass] using hnorm

/-! ### HELPER Statement — the `L²` diagonal field

`coordinateChangeG_L2` has the literal carrier `Lp ℝ 2 L.measure` and represents the source
random variable `M ↦ g(M,t)` by `coeFn_coordinateChangeG_L2`. Its exact lattice cocycle is
`coordinateChangeG_L2_liftShift`; the additive term is the random variable `g(M,z)`, not a
deterministic constant. The only input is the stationary law `L`; finite second moments follow
from the deterministic lift bound and require no additional premise.
-/

/-!
`coordinateChangeG_L2_lipschitz` states, verbatim:

```lean
theorem coordinateChangeG_L2_lipschitz
    (L : StationaryErgodicLozengeLaw) (t s : DiagonalPoint) :
    ‖coordinateChangeG_L2 L t - coordinateChangeG_L2 L s‖ ≤
      (15 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|) *
        coordinateLength (t - s)
```

- The stationary law and coordinates are `L`, `t`, and `s`.
- The conclusion is the uniform L² continuity bound used in the microscopic-shift helper.
- This is a helper for the proof of Proposition 6.6 [`prop:physical-height-transfer`].
-/

end TiltedIsing.Impl.Transfer

end
