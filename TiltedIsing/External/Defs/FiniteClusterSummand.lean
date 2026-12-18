-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.ClusterSummand

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

/-- Same summand restricted to tuples with all entries in `Λ`. -/
noncomputable def finiteClusterSummand (incompatible : P → P → Prop) (w : P → ℂ)
    (Λ : Finset P) (p : Σ n : ℕ, Fin (n + 1) → P) : ℂ := by
  classical
  exact if ∀ i, p.2 i ∈ Λ then clusterSummand incompatible w p else 0

end TiltedIsing.Impl.RGExternalDraft

end
