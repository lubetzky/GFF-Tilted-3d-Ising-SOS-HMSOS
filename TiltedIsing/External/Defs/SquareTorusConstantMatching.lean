-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.QuotientNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- The all-orientation-2 matching witnesses that the finite torus partition function is
nonzero. -/
def squareTorusConstantMatching (n : ℕ) : SquareTorusOrientationMatching n :=
  ⟨fun _ => 2, by intro v; simp [quotientNeighbor]⟩

end TiltedIsing.Impl.Dimers

end
