-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.KasteleynSymbol

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- Reciprocal of a nonzero Kasteleyn symbol; the nonvanishing condition is explicit as required
for the source inverse in §5.1 [`sec:fat-determinant`]. -/
noncomputable def kasteleynReciprocal (w : LiquidHoneycombWeights) (k : ℝ × ℝ)
    (_h : kasteleynSymbol w k ≠ 0) : ℂ := (kasteleynSymbol w k)⁻¹

end TiltedIsing.Impl.RG

end
