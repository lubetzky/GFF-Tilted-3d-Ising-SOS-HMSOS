-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedDressedParameters
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
import Mathlib.Tactic

/-! # GMT20 inverse momentum and the adapted Gaussian

The inverse chart in GMT20 gives the physical Gaussian momentum explicitly.
The equality to a dressed map is stated through its coordinate entries; the
construction of matching parameters and orientation remains separate.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference

/-- GMT20's inverse-chart norm is the norm of its unnormalized numerator,
    divided by the positive square root of its discriminant. -/
theorem referencePlanar_gmt20_chartInv_norm (P : GMT20Parameters) (q : ℝ × ℝ) :
    GMT20Parameters.planeNorm (P.chartInv q) =
      momentumNorm (-P.alpha2 * q.1 - P.beta2 * q.2,
        P.alpha1 * q.1 + P.beta1 * q.2) / Real.sqrt P.discriminant := by
  have h := momentumNorm_div
    (-P.alpha2 * q.1 - P.beta2 * q.2, P.alpha1 * q.1 + P.beta1 * q.2)
    (Real.sqrt P.discriminant) P.sqrtDisc_pos
  change momentumNorm (P.chartInv q) = _
  simpa [GMT20Parameters.chartInv,
    GMT20Parameters.sqrtDisc, div_eq_mul_inv, mul_comm] using h

/-- The physical GMT20 Gaussian multiplier equals the transported multiplier
at width `s / √Δ`, whenever the actual adapted map has the GMT20 numerator. -/
theorem referencePlanar_gmt20_gaussian_multiplier_of_coordinate
    (P : GMT20Parameters) (A : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (hA : ∀ q : ℝ × ℝ, A.A q =
      (-P.alpha2 * q.1 - P.beta2 * q.2, P.alpha1 * q.1 + P.beta1 * q.2))
    (q : ℝ × ℝ) :
    Real.exp (-(GMT20Parameters.planeNorm (P.chartInv q))^2 / 4) =
      Real.exp (-((s / Real.sqrt P.discriminant)^2 *
        (momentumNorm (A.A q) / s)^2) / 4) := by
  rw [referencePlanar_gmt20_chartInv_norm, ← hA q]
  exact referencePlanar_adaptedGaussian_multiplier s P.discriminant _ hs P.discriminant_pos'

end TiltedIsing.Impl.RG
