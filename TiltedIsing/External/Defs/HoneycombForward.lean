-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.HoneycombNeighborCoord

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The directed black-to-white incidence relation used to construct the honeycomb. -/
def honeycombForward (v w : HexVertex) : Prop :=
  v.2 = true ∧ w.2 = false ∧ ∃ i : Fin 3, w.1 = honeycombNeighborCoord v.1 i

end TiltedIsing.Impl.Lozenge

end
