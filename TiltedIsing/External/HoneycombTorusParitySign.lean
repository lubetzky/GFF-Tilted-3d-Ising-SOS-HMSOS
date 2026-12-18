-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.TorusMatchingPerm
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.HoneycombTorusMatchingLift_of_injective
public import TiltedIsing.External.Defs.MatchingHeight
public import TiltedIsing.External.Defs.QuotientNeighbor

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge

/-- General torus parity-sign input: Kenyon, Lectures on dimers, §4.2,
Lemma 5, p. 25; KOS06, §3.1.2, p. 1028 and Proposition 3.1, p. 1029. -/
def HoneycombTorusParitySignInput : Prop :=
  ∀ (L : AddSubgroup HexCoord)
    [Fintype (HexCoord ⧸ L)] [DecidableEq (HexCoord ⧸ L)]
    (hL : ∀ v, Function.Injective (quotientNeighbor L v))
    (M N : HoneycombTorusMatching L),
    (∀ t : L,
      Even
        (matchingHeight (M.lift_of_injective hL) t.val -
         matchingHeight (N.lift_of_injective hL) t.val)) →
    Equiv.Perm.sign (torusMatchingPerm M) =
      Equiv.Perm.sign (torusMatchingPerm N)

end TiltedIsing.Impl.Dimers

end
