-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.TranslateHex
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HoneycombNeighborCoord
public import TiltedIsing.External.Defs.HoneycombWhiteNeighborCoord
public import TiltedIsing.External.Defs.BlackVertex
public import TiltedIsing.External.Defs.WhiteVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Translation of a complete matching by a lattice vector, for the translation action in the
definition of an ergodic Gibbs measure in KOS06, §2.2.1. -/
def translatePlaneMatching (t : HexCoord) (M : PlaneHoneycombMatching) :
    PlaneHoneycombMatching := by
  refine ⟨fun v => M.val (translateHex (-t) v), ?_⟩
  have quotientHex_eq_iff (L : AddSubgroup HexCoord) (v w : HexVertex) :
      quotientHex L v = quotientHex L w ↔ v.1 - w.1 ∈ L ∧ v.2 = w.2 := by
    simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem]
  have lozengeNeighbor_translate (t : HexCoord) (v : HexVertex) (i : Fin 3) :
      lozengeNeighbor (translateHex t v) i = translateHex t (lozengeNeighbor v i) := by
    rcases v with ⟨⟨x,y⟩, b⟩
    rcases t with ⟨a,c⟩
    cases b <;> fin_cases i <;>
      ext <;> simp [lozengeNeighbor, translateHex, honeycombNeighborCoord,
        honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> ring
  constructor
  · intro v w h
    apply M.property.1
    simpa [quotientHex_eq_iff, translateHex] using h
  · intro v
    have h := M.property.2 (translateHex (-t) v)
    change M.val (translateHex (-t)
      (lozengeNeighbor v (M.val (translateHex (-t) v)))) =
      M.val (translateHex (-t) v)
    rw [← lozengeNeighbor_translate]
    exact h

end TiltedIsing.Impl.Dimers

end
