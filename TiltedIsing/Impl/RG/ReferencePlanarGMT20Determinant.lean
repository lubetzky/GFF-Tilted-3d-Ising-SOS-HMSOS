-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGMT20Coordinate
import Mathlib.Tactic

/-! # Determinant of the adapted coordinate map

The column expression used in the GMT20 parameter dictionary is the
coordinate-independent determinant used in the transport Jacobian.
-/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference

/-- The column determinant agrees with the determinant of the linear map. -/
theorem referencePlanar_coordinateDet_eq_det (A : AdaptedInfraredCutoffData) :
    referencePlanar_coordinateDet A = LinearMap.det A.A.toLinearEquiv.toLinearMap := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [referencePlanar_coordinateDet, LinearMap.toMatrix_apply,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.finTwoProd, LinearEquiv.finTwoArrow]

/-- Invertibility rules out a zero coordinate determinant. -/
theorem referencePlanar_coordinateDet_ne_zero (A : AdaptedInfraredCutoffData) :
    referencePlanar_coordinateDet A ≠ 0 := by
  rw [referencePlanar_coordinateDet_eq_det]
  exact (LinearEquiv.isUnit_det' A.A.toLinearEquiv).ne_zero

/-- The multiplier identification uses the determinant appearing in the
Jacobian and in the width `s / √Δ`. -/
theorem referencePlanar_gmt20Parameters_multiplier_det
    (A : AdaptedInfraredCutoffData) (h : 0 < referencePlanar_coordinateDet A)
    (χ : GMT20AdmissibleProfile) (s : ℝ) (hs : 0 < s) (q : ℝ × ℝ) :
    let P := referencePlanar_gmt20Parameters A h χ
    Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
      Real.exp (-((s / Real.sqrt (LinearMap.det A.A.toLinearEquiv.toLinearMap))^2 *
        (momentumNorm (A.A q) / s)^2) / 4) := by
  simpa only [referencePlanar_gmt20Parameters_discriminant,
    referencePlanar_coordinateDet_eq_det] using
    referencePlanar_gmt20Parameters_multiplier A h χ s hs q

/-- The actual dressed adapted map has nonzero column determinant. -/
theorem referencePlanar_dressed_coordinateDet_ne_zero
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) :
    referencePlanar_coordinateDet
      (honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y) ≠ 0 :=
  referencePlanar_coordinateDet_ne_zero _

/-- For a positively oriented dressed map, the constructed GMT20 Gaussian
multiplier has precisely the transported width at its fixed initial scale. -/
theorem referencePlanar_dressed_gmt20_multiplier_det
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar)
    (h : 0 < referencePlanar_coordinateDet
      (honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y))
    (χ : GMT20AdmissibleProfile) (q : ℝ × ℝ) :
    let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let s := infraredScale A.shell 0
    let P := referencePlanar_gmt20Parameters A h χ
    Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
      Real.exp (-((s / Real.sqrt (LinearMap.det A.A.toLinearEquiv.toLinearMap))^2 *
        (momentumNorm (A.A q) / s)^2) / 4) := by
  exact referencePlanar_gmt20Parameters_multiplier_det _ h χ _
    (referencePlanar_dressed_scale_det_pos y).1 q

end TiltedIsing.Impl.RG
