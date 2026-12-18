-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.SquareHoneycombTorusFintype
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- The orientation carrier is finite because its domain and range are finite. -/
@[instance] noncomputable def squareTorusOrientationMatchingFintype (n : ℕ) :
    Fintype (SquareTorusOrientationMatching n) := Fintype.ofFinite _

end TiltedIsing.Impl.Dimers

end
