-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGMT20Momentum
import Mathlib.Tactic

/-! # GMT20 parameters from an oriented adapted map

The four velocities are read from the columns of the adapted map. Positive
orientation is kept explicit; the source permits a flavor exchange otherwise.
-/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference

/-- The column determinant of an adapted map. -/
@[expose] noncomputable def referencePlanar_coordinateDet (A : AdaptedInfraredCutoffData) : ℝ :=
  (A.A (1, 0)).1 * (A.A (0, 1)).2 - (A.A (0, 1)).1 * (A.A (1, 0)).2

/-- GMT20 velocities associated with the columns of a positively oriented map. -/
@[expose] noncomputable def referencePlanar_gmt20Parameters
    (A : AdaptedInfraredCutoffData) (h : 0 < referencePlanar_coordinateDet A)
    (χ : GMT20AdmissibleProfile) : GMT20Parameters where
  alpha1 := (A.A (1, 0)).2
  alpha2 := -(A.A (1, 0)).1
  beta1 := (A.A (0, 1)).2
  beta2 := -(A.A (0, 1)).1
  discriminant_pos := by
    dsimp [referencePlanar_coordinateDet] at h
    nlinarith
  Z := 1
  Z_pos := by norm_num
  chi := χ

/-- The constructed discriminant is the column determinant. -/
theorem referencePlanar_gmt20Parameters_discriminant
    (A : AdaptedInfraredCutoffData) (h : 0 < referencePlanar_coordinateDet A)
    (χ : GMT20AdmissibleProfile) :
    (referencePlanar_gmt20Parameters A h χ).discriminant =
      referencePlanar_coordinateDet A := by
  dsimp [GMT20Parameters.discriminant, referencePlanar_gmt20Parameters,
    referencePlanar_coordinateDet]
  ring

/-- The adapted map is recovered from its two columns. -/
theorem referencePlanar_adapted_columns (A : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    A.A q = (q.1 * (A.A (1, 0)).1 + q.2 * (A.A (0, 1)).1,
      q.1 * (A.A (1, 0)).2 + q.2 * (A.A (0, 1)).2) := by
  have hq : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    A.A q = A.A (q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ)) := congrArg A.A hq
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      rfl

/-- The constructed GMT20 numerator is exactly the adapted map. -/
theorem referencePlanar_gmt20Parameters_coordinate
    (A : AdaptedInfraredCutoffData) (h : 0 < referencePlanar_coordinateDet A)
    (χ : GMT20AdmissibleProfile) (q : ℝ × ℝ) :
    let P := referencePlanar_gmt20Parameters A h χ
    A.A q = (-P.alpha2 * q.1 - P.beta2 * q.2,
      P.alpha1 * q.1 + P.beta1 * q.2) := by
  rw [referencePlanar_adapted_columns]
  dsimp [referencePlanar_gmt20Parameters]
  ext <;> ring

/-- The physical and transported Gaussian multipliers agree for the
constructed positively oriented GMT20 parameters. -/
theorem referencePlanar_gmt20Parameters_multiplier
    (A : AdaptedInfraredCutoffData) (h : 0 < referencePlanar_coordinateDet A)
    (χ : GMT20AdmissibleProfile) (s : ℝ) (hs : 0 < s) (q : ℝ × ℝ) :
    let P := referencePlanar_gmt20Parameters A h χ
    Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
      Real.exp (-((s / Real.sqrt P.discriminant)^2 *
        (momentumNorm (A.A q) / s)^2) / 4) := by
  exact referencePlanar_gmt20_gaussian_multiplier_of_coordinate _ A s hs
    (referencePlanar_gmt20Parameters_coordinate A h χ) q

end TiltedIsing.Impl.RG
