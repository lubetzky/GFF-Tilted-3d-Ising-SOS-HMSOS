-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Even-numbered Lean indices are the + Dirac entry (γ = 1 and 3). -/
def plusChirality (γ : Fin 4) : Bool := γ.val % 2 == 0

end TiltedIsing.Impl.Reference.GMT17Native
