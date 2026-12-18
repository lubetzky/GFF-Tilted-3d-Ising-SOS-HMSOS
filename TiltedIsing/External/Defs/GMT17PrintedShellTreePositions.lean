-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TiltedIsing.External.Defs.GMT17PrintedChildPositions
public import TiltedIsing.External.Defs.GMT17PrintedShellTree

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Recursively place the endpoints relative to the first endpoint
of the ordered tree in (6.64), p. 61. The root's common translation
is evaluated using the periodic conserving delta of (6.17), p. 49. -/
def ShellTree.Positions : (j : ℕ) → ShellTree j → Type
  | 0, ⟨s, _⟩ => ChildPositions (fun _ : Fin (s + 1) => Unit)
  | j + 1, .inl τ => Positions j τ
  | j + 1, .inr ⟨_, children⟩ => ChildPositions fun i =>
    match children i with
    | .inl _ => Unit
    | .inr τ => Positions j τ

end TiltedIsing.Impl.Reference.GMT17Printed
