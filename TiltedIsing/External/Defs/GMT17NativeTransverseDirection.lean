-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativeBondDirection
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The direction along a sequence of adjacent parallel bonds. -/
def transverseDirection (horizontal : Bool) : Position := bondDirection (!horizontal)

end TiltedIsing.Impl.Reference.GMT17Native
