-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17NativePosition

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Relative placements of children sharing the first child's anchor,
as in the spatial sum of (6.64), p. 61. -/
abbrev ChildPositions {s : ℕ} (P : Fin (s + 1) → Type) :=
  P 0 × (∀ i : Fin s, Position × P i.succ)

end TiltedIsing.Impl.Reference.GMT17Printed
