-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.RG

/-- The weight of the orientation selected at a black vertex. -/
def planeOrientationWeight (w : LiquidHoneycombWeights) (i : Fin 3) : ℝ :=
  ![w.c, w.b, w.a] i

end TiltedIsing.Impl.Dimers

end
