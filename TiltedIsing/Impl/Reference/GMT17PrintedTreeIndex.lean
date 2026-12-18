-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedBare
public import TiltedIsing.Impl.Reference.GMT17PrintedContraction
public import TiltedIsing.External.Defs.GMT17PrintedShellTree
public import TiltedIsing.External.Defs.GMT17PrintedGN
import Mathlib.Tactic

/-! # The zero-source GN tree index in GMT17 (6.57)–(6.58) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The trivial local tree of (6.47), (6.52), pp. 53–54. -/
def GN.trivial (j : ℕ) : GN (j + 1) 1 := Sum.inl ⟨rfl⟩

/-- The one-endpoint bare tree at the top in p. 58, item (2). The
unary connected expectation also has its possible self-contractions. -/
def GN.bareEndpoint (d : ℕ) (e : BareEndpoint) : GN 0 d := ⟨0, fun _ => e⟩

theorem BareEndpoint.activity_zero (e : BareEndpoint) : e.activity 0 = 0 := by
  cases e <;> simp [BareEndpoint.activity, pow_succ]

end TiltedIsing.Impl.Reference.GMT17Printed
