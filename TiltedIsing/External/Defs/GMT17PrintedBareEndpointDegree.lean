-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The degree of a bare endpoint of (2.43)–(2.44), p. 18, in units of
two fields after removing the vacuum. -/
def BareEndpoint.degree : BareEndpoint → ℕ
  | .plaquette => 1
  | .contour _ k => k + 2

end TiltedIsing.Impl.Reference.GMT17Printed
