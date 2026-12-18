-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGaussianNormalization

/-! # Centering the Gaussian potential

The mass-one Gaussian can be separated from its local delta contribution on
integrable test functions. This is a distributional identity only; it does not
identify insertions in the graph construction or establish their marked norm.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The normalized planar Gaussian is integrable. -/
theorem referencePlanar_gaussianPotential_integrable :
    Integrable referencePlanar_gaussianPotential := by
  have h : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num))
  have hp : Integrable (fun y : ℝ × ℝ => Real.exp (-y.1 ^ 2) * Real.exp (-y.2 ^ 2)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact h.mul_prod h
  have heq : referencePlanar_gaussianPotential = fun y =>
      ((Real.pi⁻¹ * (Real.exp (-y.1 ^ 2) * Real.exp (-y.2 ^ 2)) : ℝ) : ℂ) := by
    funext y
    unfold referencePlanar_gaussianPotential
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact (hp.const_mul _).ofReal

/-- Pairing the Gaussian minus the unit point mass at zero with a test
function equals the Gaussian average of the centered test function. -/
theorem referencePlanar_gaussianPotential_centered (f : ℝ × ℝ → ℂ)
    (hf : Integrable (fun y => referencePlanar_gaussianPotential y * f y)) :
    (∫ y, referencePlanar_gaussianPotential y * f y) - f 0 =
      ∫ y, referencePlanar_gaussianPotential y * (f y - f 0) := by
  have hc : Integrable (fun y => referencePlanar_gaussianPotential y * f 0) :=
    referencePlanar_gaussianPotential_integrable.mul_const _
  simp_rw [mul_sub]
  rw [integral_sub hf hc, integral_mul_const, referencePlanar_gaussianPotential_integral]
  simp

end TiltedIsing.Impl.RG
