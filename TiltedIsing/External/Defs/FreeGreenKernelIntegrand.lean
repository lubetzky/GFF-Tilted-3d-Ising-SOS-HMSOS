-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.KasteleynReciprocal
public import TiltedIsing.External.Defs.KasteleynSymbol
public import TiltedIsing.External.Defs.MomentumSquare

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The Fourier inverse of `1/μ`, with positive phase `exp(i k·x)`, matching the shell inverse
transform convention. The source calls this the inverse Fourier transform at §5.1 [`sec:fat-determinant`]
without printing a sign; the convention is fixed here to agree with the later shell kernels at
§5.4.1 [`sec:infrared-scales`]. The value at zeros is set to zero, which does not affect the integral. -/
noncomputable def freeGreenKernelIntegrand (w : LiquidHoneycombWeights)
    (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ := by
  classical
  exact if hk : k ∈ momentumSquare then
    (if hμ : kasteleynSymbol w k ≠ 0 then kasteleynReciprocal w k hμ else 0) *
      Complex.exp
        (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
  else 0

end TiltedIsing.Impl.RG

end
