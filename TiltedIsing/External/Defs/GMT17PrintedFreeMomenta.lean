-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

/-- Independent momenta on the conserving surface. The first site is the
anchor in (6.17) and (6.33), pp. 49 and 51. -/
abbrev FreeMomenta (n : ℕ) := Fin n → Momentum

end TiltedIsing.Impl.Reference.GMT17Printed
