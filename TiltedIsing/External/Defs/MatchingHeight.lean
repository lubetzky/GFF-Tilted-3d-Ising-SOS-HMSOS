-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching
public import TiltedIsing.External.Defs.IntegerIntegral
public import TiltedIsing.External.Defs.MatchingEastStep
public import TiltedIsing.External.Defs.MatchingNorthStep

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- A closed integer cochain has a global primitive, normalized at the origin.
The definition follows first the vertical axis and then the horizontal line;
the curl identity proves that all other paths give the same increments. -/
def matchingHeight {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) : ℤ :=
  integerIntegral (fun y => matchingNorthStep M (0,y)) p.2 +
    integerIntegral (fun x => matchingEastStep M (x,p.2)) p.1

end TiltedIsing.Impl.Lozenge

end
