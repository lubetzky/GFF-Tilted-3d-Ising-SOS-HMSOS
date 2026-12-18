-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldQuadraticRemainder

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The (P_0) quadratic remainder of (6.10), p. 48, written with the
whole remainder on the second field. -/
noncomputable def quadraticRemainderWord (w : Fin 2 → Leg) : Fin 2 → PlaneField :=
  ![planeFieldAt (w 0), planeFieldQuadraticRemainder (w 0).1 (w 1).1 (w 1).2]

end TiltedIsing.Impl.Reference.GMT17Printed
