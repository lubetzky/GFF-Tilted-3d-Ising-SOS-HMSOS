-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.KasteleynSymbol
public import TiltedIsing.External.Defs.MomentumSquare

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- The free pressure integral `∫ log |μ| dk/(2π)²` from §5.1 [`sec:fat-determinant`]. -/
noncomputable def freeDimerPressureIntegrand (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) : ℝ := by
  classical
  exact if hk : k ∈ momentumSquare then
    if hμ : kasteleynSymbol w k ≠ 0 then Real.log ‖kasteleynSymbol w k‖ else 0
  else 0

end TiltedIsing.Impl.RG

end
