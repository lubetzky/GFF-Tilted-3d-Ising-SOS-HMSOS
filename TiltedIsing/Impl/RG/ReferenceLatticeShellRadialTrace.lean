-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellRadialIntegral
public import TiltedIsing.Impl.RG.ReferenceLatticeShellLowRegion
public import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A radial profile at a scaled momentum depends only on its radius. -/
theorem referenceLattice_scaled_profile_eq_radius
    (χ : ReferenceLatticeProfile) (h : ℤ) (q : ℝ × ℝ) :
    χ.chi ((2 : ℝ) ^ (-h) • q) =
      χ.chi ((2 : ℝ) ^ (-h) • (momentumNorm q, 0)) := by
  apply χ.chi_radial
  change momentumNorm ((2 : ℝ) ^ (-h) * q.1, (2 : ℝ) ^ (-h) * q.2) =
    momentumNorm ((2 : ℝ) ^ (-h) * momentumNorm q, (2 : ℝ) ^ (-h) * 0)
  rw [momentumNorm_scale q _ (by positivity),
    momentumNorm_scale (momentumNorm q, 0) _ (by positivity)]
  congr 1
  simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (momentumNorm_nonneg q)]

/-- The continuum counterpart of any mixed endpoint trace vanishes. -/
theorem referenceLattice_mixed_endpoint_continuum_trace_eq_zero
    (χ : ReferenceLatticeProfile) (ω : Bool) (a b c d : ℤ) :
    (∫ q : ℝ × ℝ,
      (((χ.chi ((2 : ℝ) ^ (-a) • q) - χ.chi ((2 : ℝ) ^ (-b) • q)) *
        (χ.chi ((2 : ℝ) ^ (-c) • q) - χ.chi ((2 : ℝ) ^ (-d) • q)) : ℝ) : ℂ) /
          referenceDensityShellDispersion ω q ^ 2) = 0 := by
  convert referenceLattice_radial_inv_shellDispersion_sq_integral ω
    (fun r => (((χ.chi ((2 : ℝ) ^ (-a) • (r, 0)) -
      χ.chi ((2 : ℝ) ^ (-b) • (r, 0))) *
      (χ.chi ((2 : ℝ) ^ (-c) • (r, 0)) -
      χ.chi ((2 : ℝ) ^ (-d) • (r, 0))) : ℝ) : ℂ)) using 1
  congr 1
  funext q
  rw [referenceLattice_scaled_profile_eq_radius χ a q,
    referenceLattice_scaled_profile_eq_radius χ b q,
    referenceLattice_scaled_profile_eq_radius χ c q,
    referenceLattice_scaled_profile_eq_radius χ d q]
  simp only [div_eq_mul_inv]

end TiltedIsing.Impl.RG
