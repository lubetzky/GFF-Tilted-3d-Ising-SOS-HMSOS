-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Finsupp.Single
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneField

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- A field at a single position and Majorana label. -/
noncomputable def planeFieldAt (a : Leg) : PlaneField := Finsupp.single a 1

end TiltedIsing.Impl.Reference.GMT17Native
