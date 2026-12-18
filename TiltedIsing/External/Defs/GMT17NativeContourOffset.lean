-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativeBondDirection
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17NativeTransverseDirection

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock
end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Ordered sites of a length-k contour. The endpoints of each bond are
consecutive and in the positive bond direction. -/
def contourOffset (horizontal : Bool) (k : ℕ) (i : Fin (2 * k)) : Position :=
  ((i.val / 2 : ℕ) : ℤ) • transverseDirection horizontal +
    ((i.val % 2 : ℕ) : ℤ) • bondDirection horizontal

end TiltedIsing.Impl.Reference.GMT17Native
