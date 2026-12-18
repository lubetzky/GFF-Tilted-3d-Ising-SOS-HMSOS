-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.FreeGreenKernelIntegrand

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The free Green kernel, the Fourier inverse of `1/μ` with positive phase and normalization
`dk/(2π)²` (§5.1 [`sec:fat-determinant`]). -/
noncomputable def freeGreenKernel (w : LiquidHoneycombWeights) (x : ℤ × ℤ) : ℂ :=
  by
    classical
    exact (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k : ℝ × ℝ, freeGreenKernelIntegrand w x k ∂(volume.prod volume)

end TiltedIsing.Impl.RG

end
