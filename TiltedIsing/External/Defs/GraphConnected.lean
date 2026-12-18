-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteGraph
public import TiltedIsing.External.Defs.GraphAdjacent

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

def graphConnected {n : ℕ} (E : FiniteGraph n) : Prop :=
  ∀ i j : Fin (n + 1), Relation.ReflTransGen (graphAdjacent E) i j

end TiltedIsing.Impl.RGExternalDraft

end
