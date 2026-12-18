-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientNeighbor
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.QuotientHexVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The orientation selected by a torus perfect matching. -/
noncomputable def HoneycombTorusMatching.orientation {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) : Fin 3 :=
  (M.adjacent v).choose

end TiltedIsing.Impl.Lozenge

end
