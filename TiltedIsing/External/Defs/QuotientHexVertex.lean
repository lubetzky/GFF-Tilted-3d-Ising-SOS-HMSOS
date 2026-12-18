-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- A triangle of the honeycomb modulo translation by `L` (§3.1.3 [`sec:periodic-hmsos`]). -/
@[reducible] def QuotientHexVertex (L : AddSubgroup HexCoord) := (HexCoord ⧸ L) × Bool

end TiltedIsing.Impl.Lozenge

end
