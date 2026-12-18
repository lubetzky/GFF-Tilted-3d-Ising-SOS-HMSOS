-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteGraphEdge

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

abbrev FiniteGraph (n : ℕ) := Finset (FiniteGraphEdge n)

end TiltedIsing.Impl.RGExternalDraft

end
