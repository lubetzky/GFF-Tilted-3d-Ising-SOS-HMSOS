-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HoneycombOffset

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The three neighbours descend by translating the coordinate class, §3.1.3 [`sec:periodic-hmsos`]. -/
def quotientNeighbor (L : AddSubgroup HexCoord) (v : QuotientHexVertex L)
    (i : Fin 3) : QuotientHexVertex L :=
  (v.1 + if v.2 then QuotientAddGroup.mk (honeycombOffset i)
    else -QuotientAddGroup.mk (honeycombOffset i), !v.2)

end TiltedIsing.Impl.Lozenge

end
