-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthGaussian
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.RG.ReferencePlanarLocalConvergence

/-! # The fixed-width periodized Gaussian in scaled coordinates

The planar Gaussian of width `w` is obtained by scaling the unit Gaussian.
This file records the corresponding periodized potential and its uniform
supremum bound for sides `L ≥ w`. The weighted variation and Hessian bounds
needed for the endpoint comparison are separate obligations.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The width-`w` Gaussian periodization, represented in unit-width coordinates. -/
@[expose] noncomputable def referencePlanar_widthPeriodicLift (w L : ℝ)
    (x : ℝ × ℝ) : ℂ :=
  ((w ^ 2)⁻¹ : ℝ) * referenceUV_gaussianTorusPotential (L / w)
    (referenceUV_toSquareTorus (L / w) (w⁻¹ • x))

/-- The scaled periodization recovers the unit-width torus potential at width one. -/
theorem referencePlanar_widthPeriodicLift_one (L : ℝ) (x : ℝ × ℝ) :
    referencePlanar_widthPeriodicLift 1 L x =
      referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L x) := by
  unfold referencePlanar_widthPeriodicLift
  rw [div_one]
  simp

/-- For each positive width, the scaled periodizations have a bound independent
of the side once the side is at least the width. -/
theorem referencePlanar_widthPeriodicLift_uniform (w : ℝ) (hw : 0 < w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, w ≤ L → ∀ x : ℝ × ℝ,
      ‖referencePlanar_widthPeriodicLift w L x‖ ≤ B := by
  obtain ⟨vInf, v₁, v₂, hInf, _, _, hv⟩ :=
    referenceUV_gaussianTorusPotential_bounds 0 le_rfl
  refine ⟨(w ^ 2)⁻¹ * vInf, by positivity, ?_⟩
  intro L hL x
  have hp : 0 < L / w := div_pos (lt_of_lt_of_le hw hL) hw
  letI : Fact (0 < L / w) := ⟨hp⟩
  have hside : 1 ≤ L / w := (one_le_div hw).2 hL
  have hbound := (hv (L / w) hside).supNorm
    (referenceUV_toSquareTorus (L / w) (w⁻¹ • x))
  unfold referencePlanar_widthPeriodicLift
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg w))]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sq_nonneg w))

/-- At fixed positive width the periodized potential converges pointwise to
the corresponding planar Gaussian as the side tends to infinity. -/
theorem referencePlanar_widthPeriodicLift_tendsto (w : ℝ) (hw : 0 < w)
    (x : ℝ × ℝ) :
    Tendsto (fun L => referencePlanar_widthPeriodicLift w L x) atTop
      (𝓝 (referencePlanar_widthPotential w x)) := by
  have hs : Tendsto (fun L : ℝ => L / w) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr hw))
  have h := (referencePlanar_gaussianTorusPotential_tendsto (w⁻¹ • x)).comp hs
  change Tendsto (fun L => (((w ^ 2)⁻¹ : ℝ) : ℂ) *
    referenceUV_gaussianTorusPotential (L / w)
      (referenceUV_toSquareTorus (L / w) (w⁻¹ • x))) atTop
    (𝓝 ((((w ^ 2)⁻¹ : ℝ) : ℂ) * referencePlanar_gaussianPotential (w⁻¹ • x)))
  exact h.const_mul _

end TiltedIsing.Impl.RG
