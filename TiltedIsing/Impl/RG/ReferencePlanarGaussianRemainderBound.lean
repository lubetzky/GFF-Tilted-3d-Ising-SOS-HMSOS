-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGaussianRemainder

/-! # Centered Gaussian insertion bound

A single Gaussian-minus-local insertion is bounded by any integrable
majorant for the centered integrand. This is an analytic ingredient; the
reference-graph identification and the required weighted majorant remain to
be proved.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- A centered insertion is controlled by an integrable pointwise majorant. -/
theorem referencePlanar_gaussianPotential_centered_norm_le_of_majorant
    (f : ℝ × ℝ → ℂ) (b : ℝ × ℝ → ℝ)
    (hf : Integrable (fun y => referencePlanar_gaussianPotential y * f y))
    (hb : Integrable b)
    (hbound : ∀ᵐ y, ‖referencePlanar_gaussianPotential y * (f y - f 0)‖ ≤ b y) :
    ‖(∫ y, referencePlanar_gaussianPotential y * f y) - f 0‖ ≤ ∫ y, b y := by
  rw [referencePlanar_gaussianPotential_centered f hf]
  have hc : Integrable (fun y => referencePlanar_gaussianPotential y * (f y - f 0)) := by
    have he : (fun y => referencePlanar_gaussianPotential y * (f y - f 0)) =
        (fun y => referencePlanar_gaussianPotential y * f y) -
          (fun y => referencePlanar_gaussianPotential y * f 0) := by
      funext y
      exact mul_sub _ _ _
    rw [he]
    exact hf.sub (referencePlanar_gaussianPotential_integrable.mul_const (f 0))
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hc.norm hb hbound)

end TiltedIsing.Impl.RG
