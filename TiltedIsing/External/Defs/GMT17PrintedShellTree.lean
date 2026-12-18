-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Trees having a shell vertex at scale −j after the root at −j−1.
At the top the children are the bare monomials. Below the top a unary
continuation has a previous tree as its child. A branching vertex
can also have local quartic endpoints, each on scale 1−j carrying
λ₋ⱼ. This implements p. 58, items (1)–(3), with ordered children
as in the factorial expansion (6.52), p. 54, and (6.58), p. 58.
A unary top vertex also represents the one-endpoint bare trees. -/
def ShellTree : ℕ → Type
  | 0 => Σ s : ℕ, Fin (s + 1) → BareEndpoint
  | j + 1 => ShellTree j ⊕ (Σ s : ℕ, Fin (s + 2) → Unit ⊕ ShellTree j)

end TiltedIsing.Impl.Reference.GMT17Printed
