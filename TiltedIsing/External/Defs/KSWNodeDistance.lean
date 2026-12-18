-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWTorusPoint

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def nodeDistance (p : TorusPoint) : ℝ :=
  Real.sqrt (‖p.1 - 1‖ ^ 2 + ‖p.2 - 1‖ ^ 2)

end

end TiltedIsing.KSWDraft

end
