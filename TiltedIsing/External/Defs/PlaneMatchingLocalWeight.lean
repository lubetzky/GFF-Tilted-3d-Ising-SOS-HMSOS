-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.PlaneOrientationWeight
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.HexVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The local Boltzmann factor from the black vertices in a finite region. It is the product of
the edge weights for the interior matching in the KOS06, §2.2.1 conditional Gibbs rule. -/
def planeMatchingLocalWeight (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (M : PlaneHoneycombMatching) : ℝ :=
  ∏ v ∈ S, if v.2 then planeOrientationWeight w (M.val v) else 1

end TiltedIsing.Impl.Dimers

end
