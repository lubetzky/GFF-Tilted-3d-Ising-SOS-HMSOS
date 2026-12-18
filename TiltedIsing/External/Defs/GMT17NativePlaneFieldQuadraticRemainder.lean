-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.GMT17NativePlaneField
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldJet
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- The entire quadratic remainder occupies one field slot. -/
noncomputable def planeFieldQuadraticRemainder (x y : Position) (γ : Fin 4) : PlaneField :=
  planeFieldAt (y, γ) - planeFieldJet x y γ

end TiltedIsing.Impl.Reference.GMT17Native
