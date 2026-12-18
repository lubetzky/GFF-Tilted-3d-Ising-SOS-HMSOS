-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.UrsellCoefficient

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

/-- Cluster-series summand indexed by pairs `(n, xs)`, `xs : Fin (n+1) → P`
(Friedli--Velenik `φ = φᵀ/m!`, `m = n+1`). -/
noncomputable def clusterSummand (incompatible : P → P → Prop) (w : P → ℂ)
    (p : Σ n : ℕ, Fin (n + 1) → P) : ℂ :=
  (1 / (Nat.factorial (p.1 + 1) : ℂ)) *
    (ursellCoefficient incompatible p.2 * ∏ i : Fin (p.1 + 1), w (p.2 i))

end TiltedIsing.Impl.RGExternalDraft

end
