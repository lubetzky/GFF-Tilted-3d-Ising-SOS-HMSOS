-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWPeriods

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def nodeRatio (E : PeriodMatrix) (χ p : TorusPoint) : TorusPoint :=
  let nodePhase := periods E p
  (χ.1 / nodePhase.1, χ.2 / nodePhase.2)

end

end TiltedIsing.KSWDraft

end
