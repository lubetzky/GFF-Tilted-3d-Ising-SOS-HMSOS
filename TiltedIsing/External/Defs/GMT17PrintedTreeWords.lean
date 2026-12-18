-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedMonomial

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- A finite polynomial of positive even degree used in (6.58), p. 58. -/
abbrev TreeWords := List (Σ d : ℕ, PlaneGroupedMonomial d)

end TiltedIsing.Impl.Reference.GMT17Printed
