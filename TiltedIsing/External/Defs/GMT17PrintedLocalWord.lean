-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The local quartic endpoint at a lattice point, already in the units
of (6.47), p. 53. The phases of the four distinct onsite colors multiply
to one. -/
noncomputable def localWord (w : ℝ) (x : Position) : TreeWords :=
  [⟨1, ⟨(w : ℂ), fun i => planeFieldAt (x, i)⟩⟩]

end TiltedIsing.Impl.Reference.GMT17Printed
