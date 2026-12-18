-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeCutoffLift
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- Allowed relative modes of (2.35)–(2.37), pp. 17–18. The lift uses the
product top (C.2) and the radial dilation of (C.3), at width π/6, pp. 85–86. -/
def allowedModes (j : ℕ) : Set Momentum :=
  Function.support (GMT17Native.cutoffLift j)

end TiltedIsing.Impl.Reference.GMT17Printed
