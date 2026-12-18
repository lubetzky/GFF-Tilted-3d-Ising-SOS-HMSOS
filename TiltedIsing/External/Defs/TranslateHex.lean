-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- Translation of a triangle preserves its colour. -/
def translateHex (t : HexCoord) (v : HexVertex) : HexVertex := (v.1 + t, v.2)

end TiltedIsing.Impl.Lozenge

end
