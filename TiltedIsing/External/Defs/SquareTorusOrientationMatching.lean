-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- A torus matching recorded by its orientation at every quotient triangle. -/
@[reducible] def SquareTorusOrientationMatching (n : ℕ) :=
  {f : QuotientHexVertex (squareHoneycombPeriod n) → Fin 3 //
    ∀ v, f (quotientNeighbor (squareHoneycombPeriod n) v (f v)) = f v}

end TiltedIsing.Impl.Dimers

end
