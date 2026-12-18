-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Tactic.Positivity
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

/-- Reduce a momentum modulo the reciprocal lattice, as in the periodic
delta in (6.17), p. 49. -/
noncomputable def wrapMomentum (p : Momentum) : Momentum :=
  (toIocMod (p := 2 * Real.pi) (by positivity) (-Real.pi) p.1,
    toIocMod (p := 2 * Real.pi) (by positivity) (-Real.pi) p.2)

end TiltedIsing.Impl.Reference.GMT17Printed
