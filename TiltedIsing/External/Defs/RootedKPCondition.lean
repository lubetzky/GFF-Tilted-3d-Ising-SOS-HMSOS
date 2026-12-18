-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def rootedKPCondition (incompatible : P → P → Prop) (w : P → ℂ)
    (a : P → ℝ) : Prop := by
  classical
  exact ∀ γ₀, (∑' γ, if incompatible γ γ₀ then ‖w γ‖ * Real.exp (a γ) else 0) ≤ a γ₀

end TiltedIsing.Impl.RGExternalDraft

end
