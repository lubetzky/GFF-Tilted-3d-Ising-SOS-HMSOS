-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- Edge weights in the coordinate convention. Orientations `0,1,2` have weights
`c,b,a`; this is the coordinate form of the symbol `a + b e^(ik₁) + c e^(ik₂)` in
§5.1 [`sec:fat-determinant`]. -/
def planeEdgeWeight (w : LiquidHoneycombWeights) (p q : HexCoord) : ℝ :=
  if q = p - (0, 1) then w.c
  else if q = p + (1, 0) then w.b
  else if q = p then w.a
  else 0

end TiltedIsing.Impl.Dimers

end
