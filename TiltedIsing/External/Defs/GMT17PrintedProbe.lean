-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedPacket

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- A test of (6.5)–(6.6), pp. 46–47. Slot i labels a distinct exterior
generator even when two colors or two packets agree. The resulting readout
is the coefficient of the product of the generators in slot order. -/
structure Probe (j n : ℕ) where
  color : Fin n → Fin 4
  packet : Fin n → Packet j

end TiltedIsing.Impl.Reference.GMT17Printed
