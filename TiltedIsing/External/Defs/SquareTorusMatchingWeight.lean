-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientNeighbor
public import TiltedIsing.External.Defs.SquareHoneycombTorusFintype
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.PlaneOrientationWeight
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The positive edge weight of a square-torus matching, with orientations `0,1,2` weighted by
`c,b,a` as in the source symbol. -/
noncomputable def squareTorusMatchingWeight {n : ℕ} (w : LiquidHoneycombWeights)
    (M : SquareTorusOrientationMatching n) : ℝ :=
  ∏ q : HexCoord ⧸ squareHoneycombPeriod n,
    planeOrientationWeight w (M.val (q, true))

end TiltedIsing.Impl.Dimers

end
