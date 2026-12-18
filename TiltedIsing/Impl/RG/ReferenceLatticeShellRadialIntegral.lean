-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellRadialAngular

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The chiral dispersion is homogeneous under real dilations. -/
theorem referenceLattice_shellDispersion_dilate (ω : Bool) (r : ℝ) (q : ℝ × ℝ) :
    referenceDensityShellDispersion ω (r * q.1, r * q.2) =
      (r : ℂ) * referenceDensityShellDispersion ω q := by
  cases ω <;> simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring

/-- Every circle has vanishing angular integral of the reciprocal squared dispersion. -/
theorem referenceLattice_inv_shellDispersion_sq_circle_integral (ω : Bool) (r : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (referenceDensityShellDispersion ω (r * Real.cos θ, r * Real.sin θ) ^ 2)⁻¹) = 0 := by
  have heq : (fun θ : ℝ =>
      (referenceDensityShellDispersion ω (r * Real.cos θ, r * Real.sin θ) ^ 2)⁻¹) =
      fun θ => ((r : ℂ) ^ 2)⁻¹ *
        (referenceDensityShellDispersion ω (Real.cos θ, Real.sin θ) ^ 2)⁻¹ := by
    funext θ
    rw [show (r * Real.cos θ, r * Real.sin θ) =
      (r * (Real.cos θ, Real.sin θ).1, r * (Real.cos θ, Real.sin θ).2) by rfl,
      referenceLattice_shellDispersion_dilate, mul_pow, mul_inv_rev]
    ring
  rw [heq, integral_const_mul, referenceLattice_inv_shellDispersion_sq_angular_integral, mul_zero]

/-- A radial weight preserves cancellation on each momentum circle. -/
theorem referenceLattice_weighted_inv_shellDispersion_sq_circle_integral
    (ω : Bool) (r : ℝ) (w : ℂ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      w * (referenceDensityShellDispersion ω (r * Real.cos θ, r * Real.sin θ) ^ 2)⁻¹) = 0 := by
  rw [integral_const_mul, referenceLattice_inv_shellDispersion_sq_circle_integral, mul_zero]

/-- The radial integral of the quadratic chiral trace vanishes in polar coordinates. -/
theorem referenceLattice_radial_inv_shellDispersion_sq_polar_integral
    (ω : Bool) (w : ℝ → ℂ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      w p.1 * (referenceDensityShellDispersion ω
        (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ^ 2)⁻¹) = 0 := by
  have heq : (fun p : ℝ × ℝ =>
      w p.1 * (referenceDensityShellDispersion ω
        (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ^ 2)⁻¹) =
      fun p => (w p.1 * ((p.1 : ℂ) ^ 2)⁻¹) *
        (referenceDensityShellDispersion ω (Real.cos p.2, Real.sin p.2) ^ 2)⁻¹ := by
    funext p
    rw [show (p.1 * Real.cos p.2, p.1 * Real.sin p.2) =
      (p.1 * (Real.cos p.2, Real.sin p.2).1,
        p.1 * (Real.cos p.2, Real.sin p.2).2) by rfl,
      referenceLattice_shellDispersion_dilate, mul_pow, mul_inv_rev]
    ring
  rw [heq, Measure.volume_eq_prod ℝ ℝ]
  rw [setIntegral_prod_mul (fun r : ℝ => w r * ((r : ℂ) ^ 2)⁻¹)
    (fun θ : ℝ => (referenceDensityShellDispersion ω (Real.cos θ, Real.sin θ) ^ 2)⁻¹)
    (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi),
    referenceLattice_inv_shellDispersion_sq_angular_integral, mul_zero]

/-- A radial weight gives zero continuum quadratic chiral trace. -/
theorem referenceLattice_radial_inv_shellDispersion_sq_integral
    (ω : Bool) (w : ℝ → ℂ) :
    (∫ q : ℝ × ℝ, w (momentumNorm q) *
      (referenceDensityShellDispersion ω q ^ 2)⁻¹) = 0 := by
  rw [← integral_comp_polarCoord_symm]
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
    p.1 • (w (momentumNorm (polarCoord.symm p)) *
      (referenceDensityShellDispersion ω (polarCoord.symm p) ^ 2)⁻¹)) = 0
  calc
    _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ((p.1 : ℂ) * w p.1) * (referenceDensityShellDispersion ω
          (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ^ 2)⁻¹ := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have ht : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := by
        simpa [add_comm] using Real.sin_sq_add_cos_sq p.2
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        nlinarith [ht]
      have hn : momentumNorm (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.1 := by
        rw [momentumNorm, hsq, Real.sqrt_sq_eq_abs, abs_of_pos hp.1]
      simp only [polarCoord_symm_apply, hn]
      change (p.1 : ℂ) * (w p.1 * _) = _
      ring
    _ = 0 := referenceLattice_radial_inv_shellDispersion_sq_polar_integral ω
      (fun r => (r : ℂ) * w r)

end TiltedIsing.Impl.RG
