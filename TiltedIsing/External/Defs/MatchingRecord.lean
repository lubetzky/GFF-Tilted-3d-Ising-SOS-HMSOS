-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.HexVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The orientation selected by the matching at every vertex of a finite set. -/
@[expose] def matchingRecord (S : Finset HexVertex) (T : PlaneHoneycombMatching) : S → Fin 3 :=
  fun v => T.val v.1

end TiltedIsing.Impl.Dimers

end
