-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.QuotientHexVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The quotient map on the triangle carrier. -/
def quotientHex (L : AddSubgroup HexCoord) (v : HexVertex) : QuotientHexVertex L :=
  (QuotientAddGroup.mk v.1, v.2)

end TiltedIsing.Impl.Lozenge

end
