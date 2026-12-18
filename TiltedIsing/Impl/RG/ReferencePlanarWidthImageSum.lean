-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthPeriodization
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient

/-! # Image representation of the fixed-width Gaussian

The scaled torus lift is the periodization of the same full Gaussian used
in the width-dependent planar family. -/

public section
namespace TiltedIsing.Impl.RG

/-- The scaled lift equals the image sum of the width-`w` Gaussian. -/
theorem referencePlanar_widthPeriodicLift_eq_imageSum (w L : ℝ) (x : ℝ × ℝ)
    (hw : 0 < w) (hL : w ≤ L) :
    referencePlanar_widthPeriodicLift w L x =
      ∑' m : ℤ × ℤ, referencePlanar_widthPotential w
        (x + (L * (m.1 : ℝ), L * (m.2 : ℝ))) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hs := referenceUV_gaussianTorusPotential_eq_tsum ((one_le_div hw).2 hL) (w⁻¹ • x)
  unfold referencePlanar_widthPeriodicLift
  rw [hs]
  rw [← Complex.ofReal_mul]
  rw [← tsum_mul_left]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
  apply congrArg (fun z : ℝ => (z : ℂ))
  have he : -(((w⁻¹ • x).1 + L / w * (m.1 : ℝ)) ^ 2 +
      ((w⁻¹ • x).2 + L / w * (m.2 : ℝ)) ^ 2) =
      -(((x + (L * (m.1 : ℝ), L * (m.2 : ℝ))).1 ^ 2 +
      (x + (L * (m.1 : ℝ), L * (m.2 : ℝ))).2 ^ 2) / w ^ 2) := by
    change -((w⁻¹ * x.1 + L / w * (m.1 : ℝ)) ^ 2 +
      (w⁻¹ * x.2 + L / w * (m.2 : ℝ)) ^ 2) =
      -(((x.1 + L * (m.1 : ℝ)) ^ 2 + (x.2 + L * (m.2 : ℝ)) ^ 2) / w ^ 2)
    field_simp
    <;> ring
  rw [he]
  ring

/-- The width-dependent lift is periodic under every period-lattice shift. -/
theorem referencePlanar_widthPeriodicLift_add_image (w L : ℝ) (x : ℝ × ℝ)
    (m : ℤ × ℤ) (hw : w ≠ 0) :
    referencePlanar_widthPeriodicLift w L
        (x + referenceUV_imageDisplacement L m) =
      referencePlanar_widthPeriodicLift w L x := by
  unfold referencePlanar_widthPeriodicLift
  have h : w⁻¹ • (x + referenceUV_imageDisplacement L m) =
      w⁻¹ • x + referenceUV_imageDisplacement (L / w) m := by
    ext <;> simp [referenceUV_imageDisplacement, div_eq_mul_inv, mul_assoc, mul_comm,
      mul_left_comm]
  rw [h, referenceUV_toSquareTorus_add_image]

end TiltedIsing.Impl.RG
