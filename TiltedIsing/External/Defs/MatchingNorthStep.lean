-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching
public import TiltedIsing.External.Defs.WhiteVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The change of diagonal cube height across a north edge. -/
def matchingNorthStep {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) : ℤ := if M.val (whiteVertex p) = 1 then -1 else 0

end TiltedIsing.Impl.Lozenge

end
