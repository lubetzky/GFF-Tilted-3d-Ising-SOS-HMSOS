-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWNodeRatio
public import TiltedIsing.External.Defs.KSWNodeDistance

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def nearestNode {m : ℕ} (E : PeriodMatrix) (χ : TorusPoint)
    (zeros : Fin (m + 1) → TorusPoint) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => nodeDistance (nodeRatio E χ (zeros j))

end

end TiltedIsing.KSWDraft

end
