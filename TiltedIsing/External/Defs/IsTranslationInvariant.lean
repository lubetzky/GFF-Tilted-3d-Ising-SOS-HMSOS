-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.TranslatePlaneMatching
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Translation invariance of a plane matching measure, stated on every finite orientation
cylinder. This is the invariance clause in KOS06, §2.2.1, p. 1025; ergodicity is not part of this
adapter. -/
def IsTranslationInvariant (μ : Measure PlaneHoneycombMatching) : Prop :=
  ∀ (t : HexCoord) (S : Finset HexVertex) (η : S → Fin 3),
    μ {M | ∀ v : S, (translatePlaneMatching t M).val v.1 = η v} =
      μ {M | ∀ v : S, M.val v.1 = η v}

end TiltedIsing.Impl.Dimers

end
