-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientHoneycomb

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- A perfect matching, encoded by its involutive adjacent mate map.
This encoding avoids choosing representatives of unordered quotient edges. -/
structure HoneycombTorusMatching (L : AddSubgroup HexCoord) where
  mate : QuotientHexVertex L → QuotientHexVertex L
  adjacent : ∀ v, (quotientHoneycomb L).Adj v (mate v)
  involutive : Function.Involutive mate

end TiltedIsing.Impl.Lozenge

end
