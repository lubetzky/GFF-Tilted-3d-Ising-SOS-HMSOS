-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWIndex2
public import TiltedIsing.External.Defs.KSWHessian

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def quadratic (H : Hessian) (x : I2 → ℝ) : ℝ := x ⬝ᵥ (H *ᵥ x)

end

end TiltedIsing.KSWDraft

end
