-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Topology

/-- The horizontal line in the diagonal sector of (6.17), p. 49.
The completed two-momentum tuple is `(-(t,0), (t,0))`. -/
def horizontal (t : ℝ) : FreeMomenta 1 := fun _ => (t, 0)

end TiltedIsing.Impl.Reference.GMT17Printed
