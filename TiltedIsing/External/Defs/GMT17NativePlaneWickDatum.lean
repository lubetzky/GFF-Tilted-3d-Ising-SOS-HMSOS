-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- Data for one signed contraction with a fixed insertion count and
output degree. The external coordinates are supplied by the output
word. The internal coordinates include all positions and colors. -/
structure PlaneWickDatum (s m : ℕ) where
  degree : Fin s → ℕ
  external : Fin (2 * (m + 1)) ↪ PlaneSlot degree
  internal : {b : PlaneSlot degree // b ∉ Set.range external} → Leg

end TiltedIsing.Impl.Reference.GMT17Native
