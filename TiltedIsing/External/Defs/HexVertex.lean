-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- A triangle, with `true` denoting black and `false` denoting white. -/
@[reducible] def HexVertex := HexCoord × Bool

end TiltedIsing.Impl.Lozenge

end
