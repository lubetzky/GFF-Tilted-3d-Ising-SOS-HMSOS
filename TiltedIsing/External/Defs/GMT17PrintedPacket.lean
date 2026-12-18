-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedAllowedModes
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- A smooth Fourier packet with support inside the slow modes of (6.5),
pp. 46–47. The density vanishes at every inactive mode. No extra
factor of χ is applied to the packet. -/
structure Packet (j : ℕ) where
  density : Momentum → ℂ
  smooth : ContDiff ℝ ∞ density
  supported : Function.support density ⊆ allowedModes j

end TiltedIsing.Impl.Reference.GMT17Printed
