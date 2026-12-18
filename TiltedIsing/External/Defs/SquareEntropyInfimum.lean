-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Subadditive

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open Filter Set
open scoped Topology

/-- The infimum of the entropy per cell of positive square blocks. -/
@[expose] noncomputable def squareEntropyInfimum (H : ℕ → ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => H n n / (n : ℝ)^2) '' Ici 1)

end TiltedIsing.Impl.Dimers

end
