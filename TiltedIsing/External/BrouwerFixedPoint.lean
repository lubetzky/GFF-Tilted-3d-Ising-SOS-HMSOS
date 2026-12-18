-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- External input: every continuous self-map of a nonempty compact convex subset of a finite-dimensional real normed space has a fixed point (L. E. J. Brouwer, Math. Ann. 71 (1912), 97–115). -/
def BrouwerFixedPointInput : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (f : E → E),
    IsCompact K → Convex ℝ K → K.Nonempty →
    ContinuousOn f K → Set.MapsTo f K K →
    ∃ x ∈ K, f x = x

end TiltedIsing.Impl.RG
