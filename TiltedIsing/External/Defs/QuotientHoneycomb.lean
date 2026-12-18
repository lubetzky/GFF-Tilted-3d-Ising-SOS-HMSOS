-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The honeycomb graph on the quotient triangles (§3.1.3 [`sec:periodic-hmsos`]).
All edges come from the honeycomb. -/
def quotientHoneycomb (L : AddSubgroup HexCoord) : SimpleGraph (QuotientHexVertex L) where
  Adj v w := ∃ i : Fin 3, w = quotientNeighbor L v i
  symm := ⟨by
    have quotientNeighbor_involutive (L : AddSubgroup HexCoord) (i : Fin 3) :
        Function.Involutive (fun v => quotientNeighbor L v i) := by
      rintro ⟨p, b⟩
      cases b <;> simp [quotientNeighbor]
    rintro v w ⟨i, rfl⟩
    exact ⟨i, (quotientNeighbor_involutive L i v).symm⟩⟩
  loopless := ⟨by
    rintro v ⟨i, hi⟩
    have hb := congrArg Prod.snd hi
    cases h : v.2 <;> simp [quotientNeighbor, h] at hb⟩

end TiltedIsing.Impl.Lozenge

end
