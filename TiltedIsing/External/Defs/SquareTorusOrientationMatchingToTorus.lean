-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.QuotientNeighbor
public import TiltedIsing.External.Defs.HexCoord

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- Convert a square-torus orientation matching to the torus mate-map carrier. -/
def SquareTorusOrientationMatching.toTorus {n : ℕ}
    (M : SquareTorusOrientationMatching n) :
    HoneycombTorusMatching (squareHoneycombPeriod n) where
  mate v := quotientNeighbor (squareHoneycombPeriod n) v (M.val v)
  adjacent v := ⟨M.val v, rfl⟩
  involutive v := by
    have quotientNeighbor_involutive (L : AddSubgroup HexCoord) (i : Fin 3) :
        Function.Involutive (fun v => quotientNeighbor L v i) := by
      rintro ⟨p, b⟩
      cases b <;> simp [quotientNeighbor]
    change quotientNeighbor (squareHoneycombPeriod n)
      (quotientNeighbor (squareHoneycombPeriod n) v (M.val v))
      (M.val (quotientNeighbor (squareHoneycombPeriod n) v (M.val v))) = v
    rw [M.property v]
    exact quotientNeighbor_involutive (squareHoneycombPeriod n) (M.val v) v

end TiltedIsing.Impl.Dimers

end
