-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWIndex2
public import TiltedIsing.External.Defs.KSWPeriodMatrix

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def rowSq (E : PeriodMatrix) (i : I2) : ℝ :=
  (E i 0 : ℝ) ^ 2 + (E i 1 : ℝ) ^ 2

end

end TiltedIsing.KSWDraft

end
