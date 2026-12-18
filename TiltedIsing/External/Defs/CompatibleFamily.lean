-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

def compatibleFamily (incompatible : P → P → Prop) (S : Finset P) : Prop :=
  ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → ¬ incompatible γ δ

end TiltedIsing.Impl.RGExternalDraft

end
