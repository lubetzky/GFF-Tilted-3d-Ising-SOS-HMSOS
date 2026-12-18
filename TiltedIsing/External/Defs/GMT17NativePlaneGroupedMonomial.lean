-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneField

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native


/-- One finite contribution to a tree term of degree 2(m+1).
The probes and weight are in the physical field basis. -/
structure PlaneGroupedMonomial (m : ℕ) where
  weight : ℂ
  field : Fin (2 * (m + 1)) → PlaneField

end TiltedIsing.Impl.Reference.GMT17Native
