-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedConservingMomenta
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedPacket
public import TiltedIsing.External.Defs.GMT17PrintedProbe

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

/-- Insert the independent packet at every external leg in the conserving
chart of (6.17), p. 49. The colors are supplied by the probe. -/
noncomputable def conservingWeight {j n : ℕ} (q : Probe j (n + 1))
    (p : FreeMomenta n) : ℂ :=
  ∏ i, (q.packet i).density (conservingMomenta p i)

end TiltedIsing.Impl.Reference.GMT17Printed
