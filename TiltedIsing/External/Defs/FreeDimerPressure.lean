-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.FreeDimerPressureIntegrand

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The free-dimer pressure `∫ log |μ(k)| dk/(2π)²` on the momentum square
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def freeDimerPressure (w : LiquidHoneycombWeights) : ℝ :=
  by
    classical
    exact (((2 * Real.pi) ^ 2) : ℝ)⁻¹ *
    ∫ k : ℝ × ℝ, freeDimerPressureIntegrand w k ∂(volume.prod volume)

end TiltedIsing.Impl.RG

end
