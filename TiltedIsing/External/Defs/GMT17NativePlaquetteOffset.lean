-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import TiltedIsing.External.Defs.GMT17NativeE1
public import TiltedIsing.External.Defs.GMT17NativeE2
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The site order in (2.52). -/
def plaquetteOffset (i : Fin 4) : Position := ![(0, 0), e₁, e₂, e₁ + e₂] i

end TiltedIsing.Impl.Reference.GMT17Native
