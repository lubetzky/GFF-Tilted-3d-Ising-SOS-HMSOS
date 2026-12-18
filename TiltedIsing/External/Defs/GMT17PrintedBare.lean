-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17PrintedAction
public import TiltedIsing.External.Defs.GMT17PrintedBareSymbol
public import TiltedIsing.External.Defs.GMT17PrintedProbe
public import TiltedIsing.External.Defs.GMT17PrintedTorusPairing

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The bare action of (6.1), p. 46 and (6.50), p. 54. Summation over
the common lattice translation of each contour imposes the periodic
conserving delta in (6.17), p. 49. -/
noncomputable def bare (a : ℝ) : Action 0 := fun d q =>
  torusPairing q (bareSymbol a d q.color)

end TiltedIsing.Impl.Reference.GMT17Printed
