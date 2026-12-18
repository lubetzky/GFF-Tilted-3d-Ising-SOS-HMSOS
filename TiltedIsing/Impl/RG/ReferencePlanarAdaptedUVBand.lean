-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedUVShell

/-! # Adapted finite ultraviolet band

The fixed adapted frame transports the entire finite spatial band. This is
the covariance part of the coordinate identification; it does not identify
the interacting coefficient measures.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The finite ultraviolet band transports without an additional
measurability hypothesis. -/
theorem referencePlanar_adapted_spatialBand
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (h : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ) :
    (∑ j ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q, Complex.exp (Complex.I *
        ((momentumPairing (D.A ((infraredScale D.shell 0)⁻¹ • q)) (-x) : ℝ) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (j : ℤ)) q : ℂ) /
          linearDispersion D.shell (if chirality then 0 else 1) q)) =
      ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        (((infraredScale D.shell 0)^2 /
          |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
            referencePlanar_spatialBand h n chirality x) := by
  apply referencePlanar_adapted_spatialBand_of_measurable D hχ
  intro j _
  exact referencePlanar_fourierShell_stronglyMeasurable _ chirality x

end TiltedIsing.Impl.RG
