-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmConditioning
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeErgodicPalm
public import TiltedIsing.Impl.Ergodic.SobolevCorrection

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

/-!
# The root-event decorrelation step

This is the Hilbert-space step of the proof of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`]. The matching-space Palm law and its exact finite-vector
conditioning identity are in `QuantitativeCoordinateChangePalmConditioning`. Here the source
root event is represented by its centered indicator in `L²`; asymptotic invariance of a bounded
sequence of finite-vector observables then gives decorrelation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter Topology
open TiltedIsing.Impl
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The `L²` indicator of the horizontal-face event `A₃(o)`. -/
noncomputable def coordinateChangePalmRootIndicatorL2
    (L : StationaryErgodicLozengeLaw) : Lp ℝ 2 L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  exact MeasureTheory.indicatorConstLp (2 : ℝ≥0∞)
    (orientation_event_measurable (blackVertex 0) 2)
    (measure_ne_top L.measure coordinateChangePalmRootEvent) 1

/-- The horizontal-face indicator has expectation `ρ₃`. -/
theorem coordinateChangePalmRootIndicator_mean
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure] :
    ergodicCorrectionFieldMean (coordinateChangePalmRootIndicatorL2 L) =
      lozengeOrientationDensity L 2 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  rw [ergodicCorrectionFieldMean_eq_integral, coordinateChangePalmRootIndicatorL2,
    MeasureTheory.integral_indicatorConstLp
      (orientation_event_measurable (blackVertex 0) 2)
      (measure_ne_top L.measure coordinateChangePalmRootEvent) 1]
  simp only [lozengeOrientationDensity, coordinateChangePalmRootEvent]
  have hzero : (0 : HexCoord) = (0, 0) := by ext <;> simp
  rw [hzero]
  simp

/-- The centered indicator is mean zero in the Koopman system of the stationary diagonal law. -/
theorem coordinateChangePalmRootIndicator_centered_mean_zero
    (L : StationaryErgodicLozengeLaw)
    [IsProbabilityMeasure L.measure]
    (A : ErgodicCorrectionFieldAction Dimers.PlaneHoneycombMatching L.measure) :
    A.koopmanSystem.mean
      (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) = 0 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hone : inner ℝ
      (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ))
      (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ)) = 1 := by
    rw [L2.inner_def]
    have hconst := Lp.coeFn_const (p := (2 : ℝ≥0∞))
      (μ := L.measure) (c := (1 : ℝ))
    calc
      _ = ∫ _ : Dimers.PlaneHoneycombMatching, (1 : ℝ) ∂L.measure := by
        apply integral_congr_ae
        filter_upwards [hconst] with M hM
        simp [hM]
      _ = 1 := by simp
  change inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) L.measure (1 : ℝ))
    (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) = 0
  rw [ergodicCorrectionFieldCenter, ergodicCorrectionFieldMean]
  rw [inner_sub_right, inner_smul_right, hone]
  ring

/-- A uniformly bounded, asymptotically invariant sequence of `L²` observables decorrelates
from the centered root indicator. For finite vectors of diagonal test pairings, the shift bounds
are supplied by `coordinateChange_microscopic_height_shift` under the exact variance input.
-/
theorem coordinateChangePalm_rootEvent_decorrelation
    (L : StationaryErgodicLozengeLaw)
    [IsProbabilityMeasure L.measure]
    (A : ErgodicCorrectionFieldAction Dimers.PlaneHoneycombMatching L.measure)
    (Y : ℕ → Lp ℝ 2 L.measure) (B : ℝ)
    (hB : 0 ≤ B) (hbounded : ∀ n, ‖Y n‖ ≤ B)
    (hshift₁ : Tendsto
      (fun n => ‖A.koopmanSystem.shift (1, 0) (Y n) - Y n‖) atTop (𝓝 0))
    (hshift₂ : Tendsto
      (fun n => ‖A.koopmanSystem.shift (0, 1) (Y n) - Y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ
      (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) (Y n))
      atTop (𝓝 0) := by
  exact meanZero_inner_tendsto_zero_of_asymptotically_invariant
    A.koopmanSystem
    (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L))
    (coordinateChangePalmRootIndicator_centered_mean_zero L A)
    Y B hB hbounded hshift₁ hshift₂

/-- The unnormalized Palm conditional mean of an `L²` observable, expressed as its pairing with
the horizontal-face indicator. Dividing by `ρ₃` is precisely conditioning on `A₃(o)`. -/
noncomputable def coordinateChangePalmRootConditionalMean
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (Y : Lp ℝ 2 L.measure) : ℝ :=
  inner ℝ (coordinateChangePalmRootIndicatorL2 L) Y /
    lozengeOrientationDensity L 2

/-- Centering the root indicator converts its inner product with `Y` into the difference between
the root-event integral and `ρ₃` times the unconditional mean. -/
theorem coordinateChangePalmRoot_centering_identity
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (Y : Lp ℝ 2 L.measure) :
    inner ℝ (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) Y =
      inner ℝ (coordinateChangePalmRootIndicatorL2 L) Y -
        lozengeOrientationDensity L 2 * ergodicCorrectionFieldMean Y := by
  rw [ergodicCorrectionFieldCenter, coordinateChangePalmRootIndicator_mean L]
  simp [ergodicCorrectionFieldMean, inner_sub_left, inner_smul_left, mul_comm]

/-- A bounded asymptotically invariant `L²` observable has the same limiting conditional and
unconditional means. For a bounded Lipschitz function of a finite vector of diagonal field tests,
the boundedness is automatic and `coordinateChange_microscopic_height_shift` supplies the two
shift limits under `LogarithmicHeightVarianceInput`. -/
theorem coordinateChangePalm_rootEvent_conditionalMean_tendsto
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (A : ErgodicCorrectionFieldAction Dimers.PlaneHoneycombMatching L.measure)
    (Y : ℕ → Lp ℝ 2 L.measure) (B : ℝ)
    (hB : 0 ≤ B) (hbounded : ∀ n, ‖Y n‖ ≤ B)
    (hshift₁ : Tendsto
      (fun n => ‖A.koopmanSystem.shift (1, 0) (Y n) - Y n‖) atTop (𝓝 0))
    (hshift₂ : Tendsto
      (fun n => ‖A.koopmanSystem.shift (0, 1) (Y n) - Y n‖) atTop (𝓝 0)) :
    Tendsto
      (fun n => coordinateChangePalmRootConditionalMean L (Y n) -
        ergodicCorrectionFieldMean (Y n)) atTop (𝓝 0) := by
  have hρ : lozengeOrientationDensity L 2 ≠ 0 :=
    (L.density_positive 2).ne'
  have hdecor := coordinateChangePalm_rootEvent_decorrelation
    L A Y B hB hbounded hshift₁ hshift₂
  have hscaled := hdecor.mul_const ((lozengeOrientationDensity L 2)⁻¹)
  have hrewrite : (fun n =>
      coordinateChangePalmRootConditionalMean L (Y n) -
        ergodicCorrectionFieldMean (Y n)) =
      fun n => inner ℝ
          (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) (Y n) /
          lozengeOrientationDensity L 2 := by
    funext n
    rw [coordinateChangePalmRootConditionalMean,
      coordinateChangePalmRoot_centering_identity]
    field_simp
  rw [hrewrite]
  simpa [div_eq_mul_inv] using hscaled

/-! ### HELPER Statement — Palm root-event decorrelation

`coordinateChangePalmRootIndicatorL2` is the indicator of `A₃(o)` in `L²`; its mean is
`lozengeOrientationDensity L 2` by `coordinateChangePalmRootIndicator_mean`.

`coordinateChangePalm_rootEvent_decorrelation` states, verbatim:

```lean
theorem coordinateChangePalm_rootEvent_decorrelation
 (L: StationaryErgodicLozengeLaw)
 (A: ErgodicCorrectionFieldAction PlaneHoneycombMatching L.measure)
 (Y: ℕ → Lp ℝ 2 L.measure) (B: ℝ)
 (hB: 0 ≤ B) (hbounded: ∀ n, ‖Y n‖ ≤ B)
 (hshift₁ : Tendsto
 (fun n => ‖A.koopmanSystem.shift (1, 0) (Y n) - Y n‖) atTop (𝓝 0))
 (hshift₂ : Tendsto
 (fun n => ‖A.koopmanSystem.shift (0, 1) (Y n) - Y n‖) atTop (𝓝 0)):
 Tendsto (fun n => inner ℝ
 (ergodicCorrectionFieldCenter (coordinateChangePalmRootIndicatorL2 L)) (Y n))
 atTop (𝓝 0)
```

`coordinateChangePalmRootConditionalMean` is the conditional expectation under the normalized
root event, represented as the root-indicator inner product divided by `ρ₃`.
`coordinateChangePalm_rootEvent_conditionalMean_tendsto` states that this conditional mean minus
the unconditional mean tends to zero for every uniformly bounded sequence with vanishing unit-
shift differences. Its finite-vector bounded-Lipschitz instances use the microscopic-shift helper.

- The stationary ergodic diagonal law and its action: `L` and `A`.
- The bounded finite-vector observable: `Y`, `B`, `hB`, and `hbounded`.
- Asymptotic invariance under each coordinate translation: `hshift₁` and `hshift₂`.
- The centered root event becomes decorrelated: the conclusion.
- Combined with the finite-vector conditioning identity in `QuantitativeCoordinateChangePalmConditioning`,
 this is the exact decorrelation mechanism. The field-specific shift estimates use
 `LogarithmicHeightVarianceInput` and are not additional assumptions on this helper.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
