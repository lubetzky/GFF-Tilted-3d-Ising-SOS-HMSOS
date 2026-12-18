-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import Mathlib.Tactic

/-! # Gaussian under scalar dilation

For the spatial coordinate change `z = s x`, the two-dimensional Jacobian
gives width `s`. This pointwise calculation does not establish the required
pushforward of the endpoint measures or identify the reference models.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The density produced by the scalar spatial dilation of the unit Gaussian. -/
@[expose] noncomputable def referencePlanar_dilatedGaussian (s : ℝ) (z : ℝ × ℝ) : ℂ :=
  ((s ^ 2)⁻¹ : ℝ) * referencePlanar_gaussianPotential (s⁻¹ • z)

/-- Its width is `s`, with normalization factor `1 / (π s²)`. -/
theorem referencePlanar_dilatedGaussian_formula (s : ℝ) (z : ℝ × ℝ) :
    referencePlanar_dilatedGaussian s z =
      (((s ^ 2)⁻¹ * Real.pi⁻¹ *
        Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / s ^ 2)) : ℝ) : ℂ) := by
  unfold referencePlanar_dilatedGaussian referencePlanar_gaussianPotential
  rw [← Complex.ofReal_mul]
  apply congrArg (fun x : ℝ => (x : ℂ))
  have he : -((s⁻¹ * z.1) ^ 2 + (s⁻¹ * z.2) ^ 2) =
      -((z.1 ^ 2 + z.2 ^ 2) / s ^ 2) := by
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  simpa [he, mul_assoc]

/-- At the origin the dilated and unit-width potentials differ unless the
positive scale is one. -/
theorem referencePlanar_dilatedGaussian_zero_ne (s : ℝ) (hs : 0 < s) (hne : s ≠ 1) :
    referencePlanar_dilatedGaussian s 0 ≠ referencePlanar_gaussianPotential 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [referencePlanar_dilatedGaussian_formula, referencePlanar_gaussianPotential,
    Prod.fst_zero, Prod.snd_zero, Complex.ofReal_re] at hh
  norm_num at hh
  rcases hh with h₁ | h₂
  · exact hne h₁
  · linarith

end TiltedIsing.Impl.RG
