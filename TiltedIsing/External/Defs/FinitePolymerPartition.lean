-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.CompatibleFamily

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def finitePolymerPartition (incompatible : P → P → Prop)
    (w : P → ℂ) (Λ : Finset P) : ℂ := by
  classical
  exact ∑ S ∈ Λ.powerset,
    if compatibleFamily incompatible S then ∏ γ ∈ S, w γ else 0

end TiltedIsing.Impl.RGExternalDraft

end
