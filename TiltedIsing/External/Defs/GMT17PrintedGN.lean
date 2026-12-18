-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17PrintedShellTree

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Zero-source GN trees of (6.57)–(6.58), p. 58, projected to degree
2(d+1), with output root at −j−1. The trivial tree is the unary
shell vertex at −j and its one normal child endpoint on scale 1−j.
Item (2) labels this endpoint by λ₋ⱼ. We read item (1)'s branching
requirement with this trivial-tree exception because the unary
all-slow term of (6.47), (6.52), pp. 53–54, requires that carry.
At the top the unary trees of `ShellTree 0` include the corresponding
one-endpoint bare monomials at endpoint scale 1. -/
def GN : ℕ → ℕ → Type
  | 0, _ => ShellTree 0
  | j + 1, d => PLift (d = 1) ⊕ ShellTree (j + 1)

end TiltedIsing.Impl.Reference.GMT17Printed
