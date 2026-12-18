-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

/-- The conserving tuple in the chart through zero relative momentum,
for the color sectors in (6.17), (6.33), pp. 49 and 51. -/
noncomputable def conservingMomenta {n : ℕ} (p : FreeMomenta n) : Fin (n + 1) → Momentum :=
  Fin.cons (-∑ i, p i) p

end TiltedIsing.Impl.Reference.GMT17Printed
