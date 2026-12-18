-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Normalization of the planar Gaussian potential

The mass-one identity permits the local delta contribution to be separated
from the Gaussian potential as a distribution. It does not by itself prove a
bound for the resulting marked remainder.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The actual planar Gaussian potential has total mass one. -/
theorem referencePlanar_gaussianPotential_integral :
    ∫ y : ℝ × ℝ, referencePlanar_gaussianPotential y = 1 := by
  have h1 : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
    simpa using (integral_gaussian (1 : ℝ))
  have h2 : (∫ y : ℝ × ℝ, Real.exp (-y.1 ^ 2) * Real.exp (-y.2 ^ 2)) = Real.pi := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    calc
      _ = (∫ x : ℝ, Real.exp (-x ^ 2)) * (∫ x : ℝ, Real.exp (-x ^ 2)) :=
        integral_prod_mul (fun x : ℝ => Real.exp (-x ^ 2)) (fun x : ℝ => Real.exp (-x ^ 2))
      _ = Real.pi := by rw [h1, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
  rw [show referencePlanar_gaussianPotential = fun y =>
      ((Real.pi⁻¹ * (Real.exp (-y.1 ^ 2) * Real.exp (-y.2 ^ 2)) : ℝ) : ℂ) by
    funext y
    unfold referencePlanar_gaussianPotential
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring]
  rw [integral_complex_ofReal, integral_const_mul, h2]
  simp [Real.pi_ne_zero]

end TiltedIsing.Impl.RG
