-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteClusterTerm

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def finiteClusterSeries (incompatible : P → P → Prop)
    (w : P → ℂ) (Λ : Finset P) : ℂ :=
  ∑' n : ℕ, finiteClusterTerm incompatible w Λ n

end TiltedIsing.Impl.RGExternalDraft

end
