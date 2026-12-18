-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- The black-vertex permutation associated to a torus matching. Its inverse is the coordinate
of the black mate of a white vertex; the matching involution proves the two inverse laws.
This is the permutation-sign convention used in KOS06, §3.1.2. -/
def torusMatchingPerm {L : AddSubgroup HexCoord} (M : HoneycombTorusMatching L) :
    Equiv.Perm (HexCoord ⧸ L) where
  toFun q := (M.mate (q, true)).1
  invFun q := (M.mate (q, false)).1
  left_inv q := by
    have torusMatching_mate_color {L : AddSubgroup HexCoord}
        (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) :
        (M.mate v).2 = !v.2 := by
      rcases M.adjacent v with ⟨i, hi⟩
      rw [hi]
      simp [quotientNeighbor]
    have hi := M.involutive (q, true)
    have hwhite : M.mate (q, true) = ((M.mate (q, true)).1, false) := by
      apply Prod.ext
      · rfl
      · simpa using torusMatching_mate_color M (q, true)
    rw [hwhite] at hi
    change (M.mate ((M.mate (q, true)).1, false)).1 = q
    exact congrArg Prod.fst hi
  right_inv q := by
    have torusMatching_mate_color {L : AddSubgroup HexCoord}
        (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) :
        (M.mate v).2 = !v.2 := by
      rcases M.adjacent v with ⟨i, hi⟩
      rw [hi]
      simp [quotientNeighbor]
    have hi := M.involutive (q, false)
    have hwhite : M.mate (q, false) = ((M.mate (q, false)).1, true) := by
      apply Prod.ext
      · rfl
      · simpa using torusMatching_mate_color M (q, false)
    rw [hwhite] at hi
    change (M.mate ((M.mate (q, false)).1, true)).1 = q
    exact congrArg Prod.fst hi

end TiltedIsing.Impl.Dimers

end
