-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- Two relative momentum coordinates in the central lift of the torus of
GMT17 (6.5)–(6.6), pp. 46–47. -/
abbrev Momentum := ℝ × ℝ

end TiltedIsing.Impl.Reference.GMT17Printed
