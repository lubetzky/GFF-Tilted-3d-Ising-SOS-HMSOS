-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRepair
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock

/-- The coupling coefficient of `Y` is the fixed Gaussian Fourier multiplier
times the corresponding coefficient of the two-density scalar. This is the
finite-cutoff algebraic bridge used when comparing the native smoothed limit
with the `Y` coefficients. -/
theorem packet8UVYcoeff_eq_gaussian_mul_twoDensityCoeff
    (D : AdaptedInfraredCutoffData) (r : ℕ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (n : ℤ × ℤ) :
    packet8UVYcoeff D r L N ω₁ ω₂ n =
      packet7Gaussian.fourier (2 * Real.pi / L * (n.1 : ℝ),
        2 * Real.pi / L * (n.2 : ℝ)) *
        (((r.factorial : ℂ)⁻¹) *
          iteratedDeriv r (fun u : ℂ => packet8UVTwoDensity D u L N ω₁ ω₂ n) 0) := by
  simp [packet8UVYcoeff, packet8UVYhat]
  ring

end TiltedIsing.Impl.RG.Weak51
end
