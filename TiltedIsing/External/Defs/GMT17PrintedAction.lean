-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedProbe

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- The tested action of (6.5)–(6.9), pp. 46–48, stored by its ordered
coefficients. Degree zero is omitted, as in V⁽ʰ⁾(0)=0 on p. 54. -/
abbrev Action (j : ℕ) := (d : ℕ) → Probe j (2 * (d + 1)) → ℂ

end TiltedIsing.Impl.Reference.GMT17Printed
