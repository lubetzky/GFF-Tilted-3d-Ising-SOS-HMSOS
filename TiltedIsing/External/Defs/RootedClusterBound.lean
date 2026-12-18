-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.RootedSummand

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def rootedClusterBound (incompatible : P → P → Prop) (w : P → ℂ)
    (a : P → ℝ) : Prop :=
  ∀ γ₀, Summable (rootedSummand incompatible w γ₀) ∧
    ∑' p, rootedSummand incompatible w γ₀ p ≤ Real.exp (a γ₀)

end TiltedIsing.Impl.RGExternalDraft

end
