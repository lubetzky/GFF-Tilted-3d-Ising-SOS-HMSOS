-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCouplingThreshold
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGaussianMultiplier
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedLinearCovariance
import Mathlib.Tactic

/-! # Dressed parameters in the adapted frame

This specializes the algebraic multiplier and linear-symbol identities to the
actual honeycomb dressed shell. Identifying the GMT20 momentum map with this
norm and transporting the full physical endpoint are separate obligations.
The absolute determinant is used here without making an orientation claim.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The actual dressed scale and absolute Jacobian are positive. -/
theorem referencePlanar_dressed_scale_det_pos
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) :
    let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    0 < infraredScale A.shell 0 ∧
      0 < |LinearMap.det A.A.toLinearEquiv.toLinearMap| := by
  constructor
  · simp [infraredScale, (honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y).shell.dStar.property]
  · exact abs_pos.mpr (LinearEquiv.isUnit_det' _).ne_zero

/-- At the actual dressed scale and Jacobian, the two displayed Gaussian
multipliers coincide. The GMT20 norm identity is not assumed here. -/
theorem referencePlanar_dressed_gaussian_multiplier
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) (q : ℝ × ℝ) :
    let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let s := infraredScale A.shell 0
    let Δ := |LinearMap.det A.A.toLinearEquiv.toLinearMap|
    Real.exp (-(momentumNorm (A.A q) / Real.sqrt Δ)^2 / 4) =
      Real.exp (-((s / Real.sqrt Δ)^2 * (momentumNorm (A.A q) / s)^2) / 4) := by
  exact referencePlanar_adaptedGaussian_multiplier _ _ _
    (referencePlanar_dressed_scale_det_pos y).1 (referencePlanar_dressed_scale_det_pos y).2

/-- The chiral factors in the actual dressed linear symbol are `i` and `-i`. -/
theorem referencePlanar_dressed_linearDispersion
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) (q : ℝ × ℝ) :
    let A := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    linearDispersion A.shell 0 q = Complex.I * referenceDensityShellDispersion true (A.A q) ∧
    linearDispersion A.shell 1 q = -Complex.I * referenceDensityShellDispersion false (A.A q) :=
  referencePlanar_adapted_linearDispersion _ q

end TiltedIsing.Impl.RG
