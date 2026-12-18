-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17PrintedChildPositions
public import TiltedIsing.External.Defs.GMT17PrintedContractChildren
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Insert the polynomials of children at their relative placements,
then take (6.58), pp. 58–59, at the root of this node. -/
noncomputable def placedChildren {s : ℕ} {P : Fin (s + 1) → Type}
    (j : ℕ) (z : ℝ) (x : Position) (p : ChildPositions P)
    (child : ∀ i, Position → P i → TreeWords) : TreeWords :=
  contractChildren j z (Fin.cases (child 0 x p.1)
    (fun i => child i.succ (x + (p.2 i).1) (p.2 i).2))

end TiltedIsing.Impl.Reference.GMT17Printed
