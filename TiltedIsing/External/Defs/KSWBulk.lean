-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWIndex2
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWTorusChart

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def bulk (P : TorusPoint → ℝ) : ℝ :=
  (1 / 2) * ∫ x in Set.Icc (0 : I2 → ℝ) 1, Real.log (P (torusChart x))

end

end TiltedIsing.KSWDraft

end
