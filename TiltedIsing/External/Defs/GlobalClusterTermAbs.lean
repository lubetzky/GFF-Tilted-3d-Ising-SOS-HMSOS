-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.ClusterSummandAbs

@[expose] public section

namespace TiltedIsing.Impl.RGExternalDraft

variable {P : Type*}

noncomputable def globalClusterTermAbs (incompatible : P → P → Prop)
    (w : P → ℂ) (n : ℕ) : ℝ :=
  ∑' xs : Fin (n + 1) → P, clusterSummandAbs incompatible w ⟨n, xs⟩

end TiltedIsing.Impl.RGExternalDraft

end
