-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.UrsellCoefficient

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

/-- Rooted summand: root `γ₀ = xs 0`, factor `1/n!` (FV: `k·φ = φᵀ/(k-1)!`, `k = n+1`). -/
noncomputable def rootedSummand (incompatible : P → P → Prop) (w : P → ℂ) (γ₀ : P)
    (p : Σ n : ℕ, Fin (n + 1) → P) : ℝ := by
  classical
  exact if p.2 0 = γ₀ then
    (1 / (Nat.factorial p.1 : ℝ)) *
      (‖ursellCoefficient incompatible p.2‖ * ∏ i : Fin p.1, ‖w (p.2 i.succ)‖)
  else 0

end TiltedIsing.Impl.RGExternalDraft

end
