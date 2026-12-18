-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolume

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Coordinate identities for the signed-volume step

Algebraic chart facts used in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. The physical/diagonal chart and its determinant are reused from
`QuantitativeCoordinateChangeVolume.lean`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- At the lifted surface height `f(t)+α·t`, the source chart sends the diagonal
point to its physical graph point `(t₁+f(t),t₂+f(t),f(t))`
(§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangePhysicalChart_surfacePoint
    (α t : DiagonalPoint) (f : ℝ) :
    coordinateChangePhysicalChart α t (f + α.1 * t.1 + α.2 * t.2) =
      (t.1 + f, t.2 + f, f) := by
  ext <;> simp [coordinateChangePhysicalChart] <;> ring

/-- The horizontal part of the source chart at the lifted surface height is
`t+e f(t)`, the nonlinear base-coordinate map in §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalBase_surfacePoint
    (α t : DiagonalPoint) (f : ℝ) :
    coordinateChangePhysicalBase α t (f + α.1 * t.1 + α.2 * t.2) =
      (t.1 + f, t.2 + f) := by
  ext <;> simp [coordinateChangePhysicalBase, coordinateChangeLinearBase] <;> ring

/-- A Lipschitz test changes by at most its Lipschitz constant times the vertical
displacement along the source chart. This is the one-slice estimate used in
eq. (6.7) [`eq:coordinate-error-second-moment`].
The max-coordinate Lipschitz bound is a convenient equivalent norm form of the
source's bounded `C¹` norm. -/
theorem coordinateChangeVolumeSlice_error_bound
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (k C : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (hcont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ C * max |x.1 - y.1| |x.2 - y.2|)
    (t : DiagonalPoint) :
    |coordinateChangeVolumeSlice α g F k t -
        coordinateChangeDiagonalSlice α g F k t| ≤
      C * |g t| ^ 2 / k ^ 3 := by
  have hkn : k ≠ 0 := ne_of_gt hk
  have hbound : ∀ r ∈ Set.uIcc (0 : ℝ) (g t),
      |F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
        F (coordinateChangeRescale k (coordinateChangeLinearBase α t))| ≤
        C * |g t| / k := by
    intro r hr
    have hrg : |r| ≤ |g t| := by
      change min (0 : ℝ) (g t) ≤ r ∧ r ≤ max 0 (g t) at hr
      by_cases hg : 0 ≤ g t
      · rw [abs_of_nonneg hg]
        have hr' : 0 ≤ r ∧ r ≤ g t := by
          simpa [min_eq_left hg, max_eq_right hg] using hr
        rw [abs_of_nonneg hr'.1]
        exact hr'.2
      · have hg' : g t ≤ 0 := le_of_not_ge hg
        rw [abs_of_nonpos hg']
        have hr' : g t ≤ r ∧ r ≤ 0 := by
          simpa [min_eq_right hg', max_eq_left hg'] using hr
        rw [abs_of_nonpos hr'.2]
        linarith
    have hfirst :
        (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)).1 -
          (coordinateChangeRescale k (coordinateChangeLinearBase α t)).1 = r / k := by
      simp [coordinateChangeRescale, coordinateChangePhysicalBase,
        coordinateChangeLinearBase]
      ring
    have hsecond :
        (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)).2 -
          (coordinateChangeRescale k (coordinateChangeLinearBase α t)).2 = r / k := by
      simp [coordinateChangeRescale, coordinateChangePhysicalBase,
        coordinateChangeLinearBase]
      ring
    have htest := hLip
        (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))
        (coordinateChangeRescale k (coordinateChangeLinearBase α t))
    rw [hfirst, hsecond, max_self] at htest
    rw [abs_div, abs_of_pos hk] at htest
    have hdiv := div_le_div_of_nonneg_right hrg (le_of_lt hk)
    have hmul := mul_le_mul_of_nonneg_left hdiv hC
    have hmul' : C * (|g t| / k) = C * |g t| / k := by ring
    exact htest.trans (hmul.trans_eq hmul')
  have hfuncont : Continuous (fun r : ℝ =>
      F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
        F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) := by
    have hmap : Continuous (fun r : ℝ =>
        coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
      simp only [coordinateChangeRescale]
      fun_prop
    exact (hcont.comp hmap).sub continuous_const
  have hinterval : IntervalIntegrable
      (fun r : ℝ =>
        F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t)))
      volume 0 (g t) := by
    exact hfuncont.intervalIntegrable 0 (g t)
  have hint : ‖∫ r in (0 : ℝ)..g t,
      (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
        F (coordinateChangeRescale k (coordinateChangeLinearBase α t)))‖ ≤
      (C * |g t| / k) * |g t| := by
    have hbase := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * |g t| / k) (fun r hr => by
        have hr' : r ∈ Set.uIcc (0 : ℝ) (g t) := Set.uIoc_subset_uIcc hr
        simpa only [← Real.norm_eq_abs] using hbound r hr')
    simpa using hbase
  have hslice := coordinateChangeVolumeSlice_subtract α g F hcont k t
  rw [hslice]
  rw [abs_mul]
  have hscalar : |k⁻¹ ^ 2| = k⁻¹ ^ 2 := abs_of_nonneg (sq_nonneg k⁻¹)
  rw [hscalar]
  have hnorm : ‖∫ r in (0 : ℝ)..g t,
      (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
        F (coordinateChangeRescale k (coordinateChangeLinearBase α t)))‖ ≤
      (C * |g t| / k) * |g t| := by
    simpa [Real.norm_eq_abs] using hint
  have hsq : 0 ≤ k⁻¹ ^ 2 := sq_nonneg k⁻¹
  have hfinal := mul_le_mul_of_nonneg_left hnorm hsq
  rw [Real.norm_eq_abs] at hfinal
  rw [← Real.norm_eq_abs]
  exact hfinal.trans (by
    field_simp [hkn]
    exact le_rfl)

/-- The signed height above the limiting plane is `r/ρ₃` in the physical chart.
This is the reference-half-space computation in §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangePhysicalChart_referenceHeight
    (α t : DiagonalPoint) (r : ℝ)
    (hρ : 0 < 1 - α.1 - α.2) :
    let x := coordinateChangePhysicalChart α t r
    x.2.2 + (α.1 / (1 - α.1 - α.2)) * x.1 +
        (α.2 / (1 - α.1 - α.2)) * x.2.1 =
      r / (1 - α.1 - α.2) := by
  dsimp
  have hρne : 1 - α.1 - α.2 ≠ 0 := ne_of_gt hρ
  field_simp [hρne]
  dsimp [coordinateChangePhysicalChart]
  ring

/-! The source's two-shear Jacobian is already proved by
`coordinateChangeChartMatrix_det`; the facts above establish the corresponding
surface and limiting-plane coordinates used before Fubini in the proof of Proposition 6.6 [`prop:physical-height-transfer`].
-/

end TiltedIsing.Impl.Transfer

end
