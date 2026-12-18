-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- Displacements of the three white neighbours of a black triangle. -/
def honeycombOffset (i : Fin 3) : HexCoord := ![(0, -1), (1, 0), (0, 0)] i

end TiltedIsing.Impl.Lozenge

end
