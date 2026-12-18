-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching
public import TiltedIsing.External.Defs.LozengeNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The mate map of a periodic plane matching, on the existing honeycomb. -/
def PeriodicHoneycombMatching.mate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (v : HexVertex) : HexVertex :=
  lozengeNeighbor v (M.val v)

end TiltedIsing.Impl.Lozenge

end
