-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWIndex2
public import TiltedIsing.External.Defs.KSWHessian
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWUnitTorus
public import TiltedIsing.External.Defs.KSWPhase
public import TiltedIsing.External.Defs.KSWQuadratic

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def positiveNode (P : TorusPoint → ℝ) (p : TorusPoint) (H : Hessian) : Prop :=
  unitTorus p ∧ P p = 0 ∧ H 0 1 = H 1 0 ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧ 0 < H.det ∧
    (fun x : I2 → ℝ => P (p.1 * phase (x 0 / 2), p.2 * phase (x 1 / 2)) -
        Real.pi ^ 2 * quadratic H x) =O[𝓝 0] (fun x => ‖x‖ ^ (3 : ℕ))

end

end TiltedIsing.KSWDraft

end
