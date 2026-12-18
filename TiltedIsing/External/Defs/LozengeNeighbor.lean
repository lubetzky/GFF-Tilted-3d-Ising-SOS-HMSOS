-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.BlackVertex
public import TiltedIsing.External.Defs.HoneycombNeighborCoord
public import TiltedIsing.External.Defs.HoneycombWhiteNeighborCoord
public import TiltedIsing.External.Defs.WhiteVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The triangle paired with `v` by a lozenge of orientation `i`. -/
def lozengeNeighbor (v : HexVertex) (i : Fin 3) : HexVertex :=
  if v.2 then whiteVertex (honeycombNeighborCoord v.1 i)
  else blackVertex (honeycombWhiteNeighborCoord v.1 i)

end TiltedIsing.Impl.Lozenge

end
