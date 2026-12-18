-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteGraph

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def graphWeight {n : ℕ} (incompatible : P → P → Prop)
    (xs : Fin (n + 1) → P) (E : FiniteGraph n) : ℂ := by
  classical
  exact ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
    if hij : i < j then
      if ⟨(i, j), hij⟩ ∈ E then
        if incompatible (xs i) (xs j) then (-1 : ℂ) else 0
      else 1
    else 1

end TiltedIsing.Impl.RGExternalDraft

end
