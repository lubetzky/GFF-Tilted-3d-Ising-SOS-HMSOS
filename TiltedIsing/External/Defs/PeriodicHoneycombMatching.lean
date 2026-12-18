-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- A periodic plane perfect matching recorded by its orientation at each triangle.
The first clause is precisely constancy under the period-translation equivalence;
the second says that the two endpoints choose each other. -/
@[reducible] def PeriodicHoneycombMatching (L : AddSubgroup HexCoord) :=
  {f : HexVertex → Fin 3 //
    (∀ v w, quotientHex L v = quotientHex L w → f v = f w) ∧
    ∀ v, f (lozengeNeighbor v (f v)) = f v}

end TiltedIsing.Impl.Lozenge

end
