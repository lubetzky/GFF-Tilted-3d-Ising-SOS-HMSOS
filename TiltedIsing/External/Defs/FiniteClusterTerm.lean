-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteClusterSummand

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def finiteClusterTerm (incompatible : P → P → Prop)
    (w : P → ℂ) (Λ : Finset P) (n : ℕ) : ℂ :=
  ∑' xs : Fin (n + 1) → P, finiteClusterSummand incompatible w Λ ⟨n, xs⟩

end TiltedIsing.Impl.RGExternalDraft

end
