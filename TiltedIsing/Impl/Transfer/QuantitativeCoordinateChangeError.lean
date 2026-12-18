-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeChart

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Integrated chart error for the coordinate change

The localization and height-square estimate in `eq:coordinate-error-second-moment`,
§6.1 [`sec:quantitative-coordinate-change`]. The chart-side integral definitions here are the
right-hand coordinate representations in the proof of Proposition 6.6 [`prop:physical-height-transfer`]; the missing graph-region bridge from
the actual piecewise physical height to these chart integrals is kept separate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The chart-side physical signed-volume integral from the proof of Proposition 6.6 [`prop:physical-height-transfer`], after the
physical region has been pulled back to `(t,r)` coordinates (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeChartPhysicalIntegral
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k : ℝ) : ℝ :=
  ∫ t, coordinateChangeVolumeSlice α g F k t

/-- The diagonal height-field integral `X_k(F ∘ A)` in chart coordinates
(§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeChartDiagonalIntegral
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k : ℝ) : ℝ :=
  ∫ t, coordinateChangeDiagonalSlice α g F k t

/-- The integrand left after subtracting the diagonal slice from the physical chart slice. -/
noncomputable def coordinateChangeChartSliceError
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k : ℝ) (t : DiagonalPoint) : ℝ :=
  coordinateChangeVolumeSlice α g F k t - coordinateChangeDiagonalSlice α g F k t

/-- The integral identity obtained by subtracting the two chart-side volume expressions.
It uses the oriented interval integral, so the equality also holds when `g t < 0`
(§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeChartedSignedVolumeSubtract
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (k : ℝ)
    (hphys : Integrable (fun t => coordinateChangeVolumeSlice α g F k t) volume)
    (hdiag : Integrable (fun t => coordinateChangeDiagonalSlice α g F k t) volume) :
    coordinateChangeChartPhysicalIntegral α g F k -
        coordinateChangeChartDiagonalIntegral α g F k =
      ∫ t, k⁻¹ ^ 2 * ∫ r in (0 : ℝ)..g t,
        (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) := by
  unfold coordinateChangeChartPhysicalIntegral coordinateChangeChartDiagonalIntegral
  rw [← integral_sub hphys hdiag]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact coordinateChangeVolumeSlice_subtract α g F hF k t

/-- On a localized chart region, the integrated test-function displacement is bounded by
the local second moment of `g`. This is the analytic estimate used in
`eq:coordinate-error-second-moment`, §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangeChartErrorOnBall_bound
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k C R : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (hcont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * max |x.1 - y.1| |x.2 - y.2|)
    (hErr : IntegrableOn
      (fun t => coordinateChangeChartSliceError α g F k t)
      (Metric.closedBall (0 : DiagonalPoint) R))
    (hG : IntegrableOn (fun t => |g t| ^ 2)
      (Metric.closedBall (0 : DiagonalPoint) R)) :
    |∫ t in Metric.closedBall (0 : DiagonalPoint) R,
        coordinateChangeChartSliceError α g F k t| ≤
      C / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) R, |g t| ^ 2 := by
  let S : Set DiagonalPoint := Metric.closedBall (0 : DiagonalPoint) R
  let c : ℝ := C / k ^ 3
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hErrAbs : IntegrableOn
      (fun t => |coordinateChangeChartSliceError α g F k t|) S := hErr.abs
  have hBound : IntegrableOn (fun t => c * |g t| ^ 2) S := hG.const_mul c
  have hpwise : ∀ t ∈ S,
      |coordinateChangeChartSliceError α g F k t| ≤ c * |g t| ^ 2 := by
    intro t ht
    have hslice := coordinateChangeVolumeSlice_error_bound α g F k C hk hC hcont hLip t
    have hcoef : C * |g t| ^ 2 / k ^ 3 = c * |g t| ^ 2 := by
      dsimp [c]
      ring
    calc
      |coordinateChangeChartSliceError α g F k t| =
          |coordinateChangeVolumeSlice α g F k t -
            coordinateChangeDiagonalSlice α g F k t| := rfl
      _ ≤ C * |g t| ^ 2 / k ^ 3 := hslice
      _ = c * |g t| ^ 2 := hcoef
  have hmono := setIntegral_mono_on hErrAbs hBound
    (Metric.isClosed_closedBall.measurableSet) (fun t ht => hpwise t ht)
  have hnorm := norm_integral_le_integral_norm
    (μ := volume.restrict S)
    (f := fun t => coordinateChangeChartSliceError α g F k t)
  calc
    |∫ t in S, coordinateChangeChartSliceError α g F k t| =
        ‖∫ t in S, coordinateChangeChartSliceError α g F k t‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∫ t in S, |coordinateChangeChartSliceError α g F k t| := by
          simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ ∫ t in S, c * |g t| ^ 2 := hmono
    _ = c * ∫ t in S, |g t| ^ 2 := by rw [integral_const_mul]
    _ = C / k ^ 3 * ∫ t in S, |g t| ^ 2 := by rfl

/-- Localized global form of the coordinate-error estimate. The hypothesis `hlocal`
is precisely the support conclusion supplied by the events `E_k` in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangeChartError_localized_bound
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k C R : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (hcont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * max |x.1 - y.1| |x.2 - y.2|)
    (hphys : Integrable (fun t => coordinateChangeVolumeSlice α g F k t) volume)
    (hdiag : Integrable (fun t => coordinateChangeDiagonalSlice α g F k t) volume)
    (hErr : IntegrableOn
      (fun t => coordinateChangeChartSliceError α g F k t)
      (Metric.closedBall (0 : DiagonalPoint) R))
    (hG : IntegrableOn (fun t => |g t| ^ 2)
      (Metric.closedBall (0 : DiagonalPoint) R))
    (hlocal : ∀ t, t ∉ Metric.closedBall (0 : DiagonalPoint) R →
      coordinateChangeChartSliceError α g F k t = 0) :
    |coordinateChangeChartPhysicalIntegral α g F k -
        coordinateChangeChartDiagonalIntegral α g F k| ≤
      C / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) R, |g t| ^ 2 := by
  let S : Set DiagonalPoint := Metric.closedBall (0 : DiagonalPoint) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have herrorInt : Integrable
      (fun t => coordinateChangeChartSliceError α g F k t) volume := hphys.sub hdiag
  have hindicator :
      (fun t => coordinateChangeChartSliceError α g F k t) =
        S.indicator (fun t => coordinateChangeChartSliceError α g F k t) := by
    funext t
    by_cases ht : t ∈ S
    · simp [ht]
    · simp [ht, hlocal t ht]
  have hglobal := coordinateChangeChartedSignedVolumeSubtract α g F hcont k hphys hdiag
  rw [hglobal]
  have hset :
      (∫ t, k⁻¹ ^ 2 * ∫ r in (0 : ℝ)..g t,
        (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) ) =
      ∫ t, coordinateChangeChartSliceError α g F k t := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact (coordinateChangeVolumeSlice_subtract α g F hcont k t).symm
  rw [hset, hindicator, integral_indicator hS]
  exact coordinateChangeChartErrorOnBall_bound α g F k C R hk hC hcont hLip hErr hG

/-! ### Statements — integrated chart helpers

`coordinateChangeChartedSignedVolumeSubtract` statement, verbatim:

```lean
theorem coordinateChangeChartedSignedVolumeSubtract
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (k : ℝ)
    (hphys : Integrable (fun t => coordinateChangeVolumeSlice α g F k t) volume)
    (hdiag : Integrable (fun t => coordinateChangeDiagonalSlice α g F k t) volume) :
    coordinateChangeChartPhysicalIntegral α g F k -
        coordinateChangeChartDiagonalIntegral α g F k =
      ∫ t, k⁻¹ ^ 2 * ∫ r in (0 : ℝ)..g t,
        (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t)))
```

- Physical/diagonal chart subtraction at §6.1 [`sec:quantitative-coordinate-change`]: the left side is the difference of the corresponding integrated chart slices.
- The oriented vertical range `0..g(t)` and the displacement-only integrand at §6.1 [`sec:quantitative-coordinate-change`]: the right side.
- Continuity/integrability: the stated `hF`, `hphys`, and `hdiag` binders.

`coordinateChangeChartError_localized_bound` statement, verbatim:

```lean
theorem coordinateChangeChartError_localized_bound
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k C R : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (hcont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * max |x.1 - y.1| |x.2 - y.2|)
    (hphys : Integrable (fun t => coordinateChangeVolumeSlice α g F k t) volume)
    (hdiag : Integrable (fun t => coordinateChangeDiagonalSlice α g F k t) volume)
    (hErr : IntegrableOn
      (fun t => coordinateChangeChartSliceError α g F k t)
      (Metric.closedBall (0 : DiagonalPoint) R))
    (hG : IntegrableOn (fun t => |g t| ^ 2)
      (Metric.closedBall (0 : DiagonalPoint) R))
    (hlocal : ∀ t, t ∉ Metric.closedBall (0 : DiagonalPoint) R →
      coordinateChangeChartSliceError α g F k t = 0) :
    |coordinateChangeChartPhysicalIntegral α g F k -
        coordinateChangeChartDiagonalIntegral α g F k| ≤
      C / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) R, |g t| ^ 2
```

- Source localization event `E_k` at §6.1 [`sec:quantitative-coordinate-change`]: `hlocal` records vanishing outside the ball.
- Bounded `C¹` test norm: `hLip` is the max-coordinate Lipschitz form with constant `C`.
- The `C k^{-3}` local integral of `g²` at eq. (6.7) [`eq:coordinate-error-second-moment`]: conclusion.
- Integrability hypotheses: finite-support/Fubini facts asserted in the source at §6.1 [`sec:quantitative-coordinate-change`].
- These are chart helpers, not the full source node `eq:coordinate-error-second-moment`.
- No claim is made that these helpers establish the proof of Proposition 6.6 [`prop:physical-height-transfer`] itself.
-/

end TiltedIsing.Impl.Transfer

end
