-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChange

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Coordinate chart for the signed-volume step

The physical/diagonal change of variables in §6.1 [`sec:quantitative-coordinate-change`].
The chart records the source coordinates `(t,r) ↦ (u,z)`, where
`z = r - α·t` and `u = t + (1,1)z`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The fixed slope vector `α=(ρ₁,ρ₂)` in the physical/diagonal chart
(§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeAlpha (L : StationaryErgodicLozengeLaw) : DiagonalPoint :=
  (lozengeOrientationDensity L 0, lozengeOrientationDensity L 1)

/-- The physical chart applied to diagonal position `t` and vertical parameter `r`:
`z=r-α·t` and `u=t+(1,1)z` (§6.1 [`sec:quantitative-coordinate-change`]). -/
def coordinateChangePhysicalChart (α : DiagonalPoint) (t : DiagonalPoint) (r : ℝ) :
    ℝ × ℝ × ℝ :=
  let z := r - α.1 * t.1 - α.2 * t.2
  (t.1 + z, t.2 + z, z)

/-- The same chart written in the source's affine form `u=At+er`.
Here `A=I-eαᵀ` and `e=(1,1)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangePhysicalChart_eq_affine
    (α : DiagonalPoint) (t : DiagonalPoint) (r : ℝ) :
    coordinateChangePhysicalChart α t r =
      ((1 - α.1) * t.1 - α.2 * t.2 + r,
        -α.1 * t.1 + (1 - α.2) * t.2 + r,
        r - α.1 * t.1 - α.2 * t.2) := by
  ext <;> dsimp [coordinateChangePhysicalChart] <;> ring

/-- The linear part of the source chart on `(t₁,t₂,r)` coordinates.
Its determinant is one, as the two shears in §6.1 [`sec:quantitative-coordinate-change`] preserve volume. -/
def coordinateChangeChartMatrix (α : DiagonalPoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = 0 then
      if j = 0 then 1 - α.1 else if j = 1 then -α.2 else 1
    else if i = 1 then
      if j = 0 then -α.1 else if j = 1 then 1 - α.2 else 1
    else
      if j = 0 then -α.1 else if j = 1 then -α.2 else 1

/-- The coordinate chart has unit Jacobian, matching the source's two-shear computation
(§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeChartMatrix_det (α : DiagonalPoint) :
    Matrix.det (coordinateChangeChartMatrix α) = 1 := by
  simp [coordinateChangeChartMatrix, Matrix.det_fin_three]
  ring

/-- The horizontal part `At` of the physical chart, with `A=I-eαᵀ`
(§6.1 [`sec:quantitative-coordinate-change`]). -/
def coordinateChangeLinearBase (α : DiagonalPoint) (t : DiagonalPoint) : DiagonalPoint :=
  (t.1 - (α.1 * t.1 + α.2 * t.2), t.2 - (α.1 * t.1 + α.2 * t.2))

/-- A point in the physical base after the vertical chart parameter `r` is included:
`u=At+er`, `e=(1,1)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
def coordinateChangePhysicalBase (α : DiagonalPoint) (t : DiagonalPoint) (r : ℝ) :
    DiagonalPoint :=
  ((coordinateChangeLinearBase α t).1 + r,
    (coordinateChangeLinearBase α t).2 + r)

/-- Rescale a physical test point by `k`, componentwise as in the source's `F(u/k)`. -/
noncomputable def coordinateChangeRescale (k : ℝ) (u : DiagonalPoint) : DiagonalPoint :=
  (u.1 / k, u.2 / k)

/-- The signed-volume slice at a fixed diagonal point, written in the `(t,r)` chart
(§6.1 [`sec:quantitative-coordinate-change`]). The interval integral is oriented, so it also covers
negative values of the centered height. -/
noncomputable def coordinateChangeVolumeSlice (α : DiagonalPoint) (g : DiagonalPoint → ℝ)
    (F : DiagonalPoint → ℝ) (k : ℝ) (t : DiagonalPoint) : ℝ :=
  k⁻¹ ^ 2 * ∫ r in (0 : ℝ)..g t,
    F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))

/-- The diagonal height slice corresponding to `X_k(F∘A)`. -/
noncomputable def coordinateChangeDiagonalSlice (α : DiagonalPoint) (g : DiagonalPoint → ℝ)
    (F : DiagonalPoint → ℝ) (k : ℝ) (t : DiagonalPoint) : ℝ :=
  k⁻¹ ^ 2 * (g t) *
    F (coordinateChangeRescale k (coordinateChangeLinearBase α t))

/-- Subtracting the diagonal slice from the physical chart slice leaves only the displacement
of the test function along `er`, exactly as in §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem coordinateChangeVolumeSlice_subtract
    (α : DiagonalPoint) (g : DiagonalPoint → ℝ) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (k : ℝ) (t : DiagonalPoint) :
    coordinateChangeVolumeSlice α g F k t - coordinateChangeDiagonalSlice α g F k t =
      k⁻¹ ^ 2 * ∫ r in (0 : ℝ)..g t,
        (F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) -
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) := by
  unfold coordinateChangeVolumeSlice coordinateChangeDiagonalSlice
  let f : ℝ → ℝ := fun r =>
    F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))
  let c : ℝ := F (coordinateChangeRescale k (coordinateChangeLinearBase α t))
  have hf : IntervalIntegrable f volume 0 (g t) := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    unfold coordinateChangeRescale coordinateChangePhysicalBase coordinateChangeLinearBase
    fun_prop
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume 0 (g t) := by
    exact intervalIntegrable_const
  have hsub : ∫ r in (0 : ℝ)..g t, (f r - c) =
      (∫ r in (0 : ℝ)..g t, f r) - (g t) * c := by
    rw [intervalIntegral.integral_sub hf hc, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  change k⁻¹ ^ 2 * (∫ r in (0 : ℝ)..g t, f r) -
      k⁻¹ ^ 2 * (g t) * c = k⁻¹ ^ 2 *
        ∫ r in (0 : ℝ)..g t, (f r - c)
  rw [show k⁻¹ ^ 2 * (∫ r in (0 : ℝ)..g t, f r) -
      k⁻¹ ^ 2 * (g t) * c = k⁻¹ ^ 2 *
        ((∫ r in (0 : ℝ)..g t, f r) - (g t) * c) by ring, ← hsub]

/-! ### Statement — coordinate chart Jacobian helper

Lean statement, verbatim:

```lean
theorem coordinateChangeChartMatrix_det (α : DiagonalPoint) :
    Matrix.det (coordinateChangeChartMatrix α) = 1
```

- Source chart parameters `α` are the binder `α : DiagonalPoint`; `coordinateChangeAlpha L` instantiates them with the orientation densities.
- The Jacobian-one conclusion is the determinant equality.
- This is a helper for the proof of Proposition 6.6 [`prop:physical-height-transfer`]; the integral-level signed-volume identity is not asserted by this helper.
-/

end TiltedIsing.Impl.Transfer

end
