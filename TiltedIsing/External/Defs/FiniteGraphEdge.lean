-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

abbrev FiniteGraphEdge (n : ℕ) :=
  {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}

end TiltedIsing.Impl.RGExternalDraft

end
