-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWTorusPoint

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def periods (E : PeriodMatrix) (p : TorusPoint) : TorusPoint :=
  (p.1 ^ E 0 0 * p.2 ^ E 0 1, p.1 ^ E 1 0 * p.2 ^ E 1 1)

end

end TiltedIsing.KSWDraft

end
