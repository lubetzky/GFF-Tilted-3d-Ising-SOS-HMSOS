-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.SquareTorusResidue
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Period subgroup of the square honeycomb torus with side length `n+3`. -/
@[reducible] def squareHoneycombPeriod (n : ℕ) : AddSubgroup HexCoord :=
  (squareTorusResidue n).ker

end TiltedIsing.Impl.Dimers

end
