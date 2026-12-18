-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import TiltedIsing.External.Defs.GMT17PrintedContractFastWords
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Multilinearly take the fast terms of the connected expectation
of the prepared child polynomials in (6.58), p. 58. Each parent's
output is a finite signed group at the given endpoint placement. -/
noncomputable def contractFastChildren (j : ℕ) (z : ℝ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) : TreeWords := by
  classical
  exact (Finset.univ : Finset (∀ i, Fin (P i).length)).toList.flatMap fun k =>
    contractFastWords j z (fun i => (P i).get (k i))

end TiltedIsing.Impl.Reference.GMT17Printed
