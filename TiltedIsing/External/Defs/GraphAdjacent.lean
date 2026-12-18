-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteGraph

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

def graphAdjacent {n : ℕ} (E : FiniteGraph n) (i j : Fin (n + 1)) : Prop :=
  if hij : i < j then ⟨(i, j), hij⟩ ∈ E
  else if hji : j < i then ⟨(j, i), hji⟩ ∈ E
  else False

end TiltedIsing.Impl.RGExternalDraft

end
