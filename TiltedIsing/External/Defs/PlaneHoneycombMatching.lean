-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- A complete plane honeycomb matching, encoded by the orientation field.
This is the period-zero specialization of `PeriodicHoneycombMatching`; the two defining
conditions say that the orientation is a perfect matching and is invariant under the trivial
period subgroup. This is KOS06, §2.1.1's plane matching carrier in the coordinates; see
also §2 [`sec:tetris`]. -/
@[reducible] def PlaneHoneycombMatching := PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord)

end TiltedIsing.Impl.Dimers

end
