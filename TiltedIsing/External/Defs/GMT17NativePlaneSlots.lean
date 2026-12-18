-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- The lexicographically ordered vertex and field slots in (6.52). -/
def planeSlots {s : ℕ} (degree : Fin s → ℕ) : List (PlaneSlot degree) :=
  (List.finRange s).flatMap fun i =>
    (List.finRange (2 * (degree i + 1))).map (Sigma.mk i)

end TiltedIsing.Impl.Reference.GMT17Native
