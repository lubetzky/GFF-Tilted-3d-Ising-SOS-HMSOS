-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
import Mathlib.Tactic

/-! # Half-variance Gaussian multipliers in the transported C.3 units -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

private theorem widthPotential_fourier_cast (w T L : ℝ)
    (hw : 0 < w) (hT : 0 < T) (e : w*T = L) [Fact (0 < L)] (p : ℤ × ℤ) :
    referenceUV_potentialFourier L
      (fun z => referencePlanar_widthTorusPotential T w hT hw
        (cast (congrArg ReferenceUVSquareTorus e.symm) z)) p = gaussianWeight T p := by
  subst L
  exact referencePlanar_widthTorusPotential_fourier T w hT hw p

/-- The transported width Gaussian has precisely the multiplier in
scaled length units, with unnormalized Haar measure. -/
theorem nativeUVTorusPotential_fourier (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (p : ℤ × ℤ) :
    referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw) p =
      gaussianWeight (L/w) p :=
  widthPotential_fourier_cast w (L/w) L hw (div_pos hL hw) (mul_div_cancel₀ L hw.ne') p

private theorem gaussianWeight_halfVariance (T : ℝ) (hT : 0 < T) (p : ℤ × ℤ) :
    gaussianWeight (Real.sqrt 2*T) p * gaussianWeight (Real.sqrt 2*T) p = gaussianWeight T p := by
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hh : ((Real.sqrt (2 : ℝ) : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hRe (b : ℤ) :
      (((2 * Real.pi / (Real.sqrt 2*T) * (b : ℝ) : ℝ) : ℂ)) =
        (((2 * Real.pi / T * (b : ℝ) : ℝ) : ℂ)) / (Real.sqrt (2 : ℝ) : ℂ) := by
    push_cast
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hS' : (Real.sqrt (2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp [hT', hS'] <;> ring
  unfold gaussianWeight
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add]
  simp only [hRe, div_pow, hh]
  congr 1 <;> congr 1 <;> ring

/-- Each Fourier coefficient of the width Gaussian is the product of
the two half-variance coefficients at the same torus period. -/
theorem nativeUVTorusPotential_halfVariance_fourier (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (p : ℤ × ℤ) :
    let q := nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos hw (by positivity))
    referenceUV_potentialFourier L q p * referenceUV_potentialFourier L q p =
      referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw) p := by
  intro q
  have hq := nativeUVTorusPotential_fourier L (w / Real.sqrt 2) hL
    (div_pos hw (by positivity)) p
  change referenceUV_potentialFourier L q p = _ at hq
  rw [hq, nativeUVTorusPotential_fourier L w hL hw]
  have hscale : L / (w / Real.sqrt 2) = Real.sqrt 2 * (L/w) := by
    rw [div_div_eq_mul_div, mul_comm L, mul_div_assoc]
  rw [hscale]
  exact gaussianWeight_halfVariance (L/w) (div_pos hL hw) p

end TiltedIsing.Impl.Reference
