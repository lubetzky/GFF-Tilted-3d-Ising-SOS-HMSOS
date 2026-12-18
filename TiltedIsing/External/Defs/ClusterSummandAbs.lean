-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.UrsellCoefficient

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def clusterSummandAbs (incompatible : P → P → Prop) (w : P → ℂ)
    (p : Σ n : ℕ, Fin (n + 1) → P) : ℝ :=
  (1 / (Nat.factorial (p.1 + 1) : ℝ)) *
    (‖ursellCoefficient incompatible p.2‖ * ∏ i : Fin (p.1 + 1), ‖w (p.2 i)‖)

end TiltedIsing.Impl.RGExternalDraft

end
