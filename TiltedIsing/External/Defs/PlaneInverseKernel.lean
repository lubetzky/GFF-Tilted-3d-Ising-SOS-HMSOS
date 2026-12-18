-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.FreeGreenKernel

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The inverse-kernel coordinate adapter. The reflected second coordinate sends the three
black-to-white offsets `(0,-1)`, `(1,0)`, `(0,0)` to Fourier exponents `(0,1)`,
`(1,0)`, `(0,0)`, respectively. This matches the Fourier convention in KOS06, Theorem 4.3,
equation (8), translated to the source symbol at §5.1 [`sec:fat-determinant`]. -/
noncomputable def planeInverseKernel (w : LiquidHoneycombWeights) (q p : HexCoord) : ℂ :=
  freeGreenKernel w (q.1 - p.1, p.2 - q.2)

end TiltedIsing.Impl.Dimers

end
