-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBubbleMoment
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import Mathlib.Tactic

/-! # Position covariance of the normalized torus reference band

See GMT20 (4.3), (4.7). Fourier generator covariance has
the factor (L^2). A pair of spatial field insertions contributes
(L^{-4}), giving the spatial shell measure (L^{-2}).
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The spatial band used in the bubble is the two-point covariance
obtained from the normalized Fourier generators on the retained
mode carrier, including a band of zero width. -/
theorem referenceUV_spatialBand_eq_normalized_modeCovariance
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_spatialBand L hL M h n ω x =
      ((L : ℂ)^4)⁻¹ * ∑ k : ReferenceDensityRetainedMode L hL M,
        let i := referenceDensityTorusFieldModeEquiv L hL M (ω, k)
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
          referenceUV_bandCovariance L hL h (h + (n : ℤ)) M i i := by
  classical
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hd (k : ReferenceDensityRetainedMode L hL M) :
      let i := referenceDensityTorusFieldModeEquiv L hL M (ω, k)
      referenceUV_bandCovariance L hL h (h+(n : ℤ)) M i i =
        (L : ℂ)^2 * ∑ j ∈ Finset.range n,
          referenceDensityShellPropagator L (h+1+(j : ℤ)) ω k.1 := by
    simp only [referenceUV_bandCovariance, Matrix.diagonal_apply_eq,
      referenceDensityTorusDecode, Equiv.symm_apply_apply, referenceUV_bandMultiplier_eq_sum]
  simp_rw [hd, mul_left_comm _ ((L : ℂ)^2)]
  rw [← Finset.mul_sum, ← mul_assoc, show ((L : ℂ)^4)⁻¹ * (L : ℂ)^2 = ((L : ℂ)^2)⁻¹ by
    field_simp]
  unfold referenceUV_spatialBand referenceDensityFiniteTorusShellKernel
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

end TiltedIsing.Impl.RG
