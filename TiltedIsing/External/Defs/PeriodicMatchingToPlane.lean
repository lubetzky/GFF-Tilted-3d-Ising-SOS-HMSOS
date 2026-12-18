-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Forget a period condition to view the periodic matching as a complete plane matching. -/
def periodicMatchingToPlane {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : PlaneHoneycombMatching := by
  refine ⟨M.val, ?_⟩
  have quotientHex_eq_iff (L : AddSubgroup HexCoord) (v w : HexVertex) :
      quotientHex L v = quotientHex L w ↔ v.1 - w.1 ∈ L ∧ v.2 = w.2 := by
    simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro v w h
    have hq := (quotientHex_eq_iff (⊥ : AddSubgroup HexCoord) v w).mp h
    have hp : v.1 = w.1 := by
      have hz : v.1 - w.1 = 0 := by simpa using hq.1
      exact sub_eq_zero.mp hz
    exact congrArg M.val (Prod.ext hp hq.2)
  · exact M.property.2

end TiltedIsing.Impl.Dimers

end
