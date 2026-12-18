-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.HoneycombForward

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The honeycomb graph; its vertices are the triangles of the triangular-lattice subdivision. -/
def honeycomb : SimpleGraph HexVertex where
  Adj v w := honeycombForward v w ∨ honeycombForward w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h
    · have hv : true = false := h.1.symm.trans h.2.1
      cases hv
    · have hv : true = false := h.1.symm.trans h.2.1
      cases hv
  ⟩

end TiltedIsing.Impl.Lozenge

end
