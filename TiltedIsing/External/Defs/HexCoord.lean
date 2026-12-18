-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- Coordinates of a vertex in the triangular lattice. -/
@[reducible] def HexCoord := ℤ × ℤ

end TiltedIsing.Impl.Lozenge

end
