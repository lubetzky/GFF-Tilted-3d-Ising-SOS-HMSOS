-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- The first-order remainder of (6.55) in the physical field basis. -/
noncomputable def planeFieldDifference (x y : Position) (γ : Fin 4) : PlaneField :=
  planeFieldAt (x, γ) - planeFieldAt (y, γ)

end TiltedIsing.Impl.Reference.GMT17Native
