-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGaussianRemainderBound

/-! # A first-moment bound for a centered Gaussian insertion

This is an analytic ingredient for the smooth-potential remainder. The
Lipschitz estimate still has to be established for the pinned graph integrands.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The coordinate first moment of the planar Gaussian is integrable. -/
theorem referencePlanar_gaussian_coordinate_moment_integrable :
    Integrable (fun y : ℝ × ℝ =>
      Real.pi⁻¹ * (|y.1| + |y.2|) * Real.exp (-y.1 ^ 2 - y.2 ^ 2)) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num))
  have h1 : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2)) := by
    have h := (integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).norm
    simpa [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  have hprod : Integrable (fun y : ℝ × ℝ =>
      (|y.1| * Real.exp (-y.1 ^ 2)) * Real.exp (-y.2 ^ 2) +
      Real.exp (-y.1 ^ 2) * (|y.2| * Real.exp (-y.2 ^ 2))) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (h1.mul_prod h0).add (h0.mul_prod h1)
  convert hprod.const_mul Real.pi⁻¹ using 1
  funext y
  rw [show -y.1 ^ 2 - y.2 ^ 2 = -y.1 ^ 2 + -y.2 ^ 2 by ring, Real.exp_add]
  ring

/-- A Lipschitz bound in the two coordinate distances controls the centered
Gaussian insertion by its finite first moment. -/
theorem referencePlanar_gaussian_centered_le_coordinate_lipschitz
    (f : ℝ × ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hf : Integrable (fun y => referencePlanar_gaussianPotential y * f y))
    (hLip : ∀ y, ‖f y - f 0‖ ≤ L * (|y.1| + |y.2|)) :
    ‖(∫ y, referencePlanar_gaussianPotential y * f y) - f 0‖ ≤
      L * ∫ y : ℝ × ℝ,
        Real.pi⁻¹ * (|y.1| + |y.2|) * Real.exp (-y.1 ^ 2 - y.2 ^ 2) := by
  have hm := referencePlanar_gaussian_coordinate_moment_integrable.const_mul L
  have hb := referencePlanar_gaussianPotential_centered_norm_le_of_majorant f
    (fun y => L * (Real.pi⁻¹ * (|y.1| + |y.2|) *
      Real.exp (-y.1 ^ 2 - y.2 ^ 2))) hf hm ?_
  · simpa [integral_const_mul] using hb
  · filter_upwards with y
    rw [norm_mul]
    have hp : ‖referencePlanar_gaussianPotential y‖ =
        Real.pi⁻¹ * Real.exp (-y.1 ^ 2 - y.2 ^ 2) := by
      unfold referencePlanar_gaussianPotential
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      congr 2 <;> ring
    rw [hp]
    calc
      _ ≤ (Real.pi⁻¹ * Real.exp (-y.1 ^ 2 - y.2 ^ 2)) *
          (L * (|y.1| + |y.2|)) := mul_le_mul_of_nonneg_left (hLip y) (by positivity)
      _ = _ := by ring

end TiltedIsing.Impl.RG
