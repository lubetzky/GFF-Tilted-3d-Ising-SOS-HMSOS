-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteGraph
public import TiltedIsing.External.Defs.GraphConnected
public import TiltedIsing.External.Defs.GraphWeight

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def ursellCoefficient {n : ℕ} (incompatible : P → P → Prop)
    (xs : Fin (n + 1) → P) : ℂ := by
  classical
  exact ∑ E : FiniteGraph n, if graphConnected E then graphWeight incompatible xs E else 0

end TiltedIsing.Impl.RGExternalDraft

end
