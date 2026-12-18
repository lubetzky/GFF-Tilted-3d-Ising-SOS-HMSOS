-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWHessian
public import TiltedIsing.External.Defs.KSWRealPeriod

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def transformed (E : PeriodMatrix) (H : Hessian) : Hessian :=
  ((realPeriod E)⁻¹).transpose * H * (realPeriod E)⁻¹

end

end TiltedIsing.KSWDraft

end
