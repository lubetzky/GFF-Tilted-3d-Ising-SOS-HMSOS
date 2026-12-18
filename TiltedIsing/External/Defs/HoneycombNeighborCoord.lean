-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The white triangle joined to a black triangle by an edge of orientation `i`. -/
def honeycombNeighborCoord (p : HexCoord) : Fin 3 → HexCoord :=
  ![p - (0, 1), p + (1, 0), p]

end TiltedIsing.Impl.Lozenge

end
