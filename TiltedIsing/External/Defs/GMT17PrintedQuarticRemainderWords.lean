-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The three (P_0) quartic remainder words in (6.55), p. 56, in the
printed order, collapsing slots 4, 3, 2. Every difference stays in one
field slot. -/
noncomputable def quarticRemainderWords (w : Fin 4 → Leg) :
    Fin 3 → Fin 4 → PlaneField :=
  let a := planeFieldAt (w 0)
  let b := planeFieldAt (w 1)
  let c := planeFieldAt (w 2)
  let d := planeFieldAt (w 3)
  let b₀ := planeFieldAt ((w 0).1, (w 1).2)
  let c₀ := planeFieldAt ((w 0).1, (w 2).2)
  let d₀ := planeFieldAt ((w 0).1, (w 3).2)
  ![![a, b, c, d - d₀], ![a, b, c - c₀, d₀], ![a, b - b₀, c₀, d₀]]

end TiltedIsing.Impl.Reference.GMT17Printed
