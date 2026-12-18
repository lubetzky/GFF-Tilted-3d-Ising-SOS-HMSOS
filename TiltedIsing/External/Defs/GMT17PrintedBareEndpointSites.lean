-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativeContourOffset
public import TiltedIsing.External.Defs.GMT17NativePlaquetteOffset
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointDegree

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The bare shape on scale 1, the plaquette (2.52), p. 20, or
the oriented contour of (2.51), p. 20. -/
def BareEndpoint.sites (e : BareEndpoint) : Fin (2 * (e.degree + 1)) → Position :=
  match e with
  | .plaquette => plaquetteOffset
  | .contour b k => contourOffset b (k + 3)

end TiltedIsing.Impl.Reference.GMT17Printed
