-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- At zero mass (2.11) assigns 1 to the horizontal bond and i to the vertical. -/
def bondPrefactor (horizontal : Bool) : ℂ := if horizontal then 1 else Complex.I

end TiltedIsing.Impl.Reference.GMT17Native
