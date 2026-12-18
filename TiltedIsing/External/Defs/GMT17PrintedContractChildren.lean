-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17PrintedContractFastChildren
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The complete connected coefficient in (6.52), p. 54, and
(6.58), p. 58. The single insertion with all fields slow has
factor (1/1!) and empty Pfaffian one, as in
`selectedNodeFactor_unary_all_slow`. At higher insertion counts
the connected expectation with only slow fields vanishes. -/
noncomputable def contractChildren (j : ℕ) (z : ℝ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) : TreeWords :=
  (if s = 0 then P 0 else []) ++ contractFastChildren j z P

end TiltedIsing.Impl.Reference.GMT17Printed
