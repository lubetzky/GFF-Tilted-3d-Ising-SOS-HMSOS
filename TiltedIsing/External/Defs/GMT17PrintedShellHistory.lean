-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The finite history of normalized quartics and relative kinetic
slopes for all shells reached by (6.53), p. 54. -/
abbrev ShellHistory (j : ℕ) := Fin (j + 1) → ℝ × ℝ

end TiltedIsing.Impl.Reference.GMT17Printed
