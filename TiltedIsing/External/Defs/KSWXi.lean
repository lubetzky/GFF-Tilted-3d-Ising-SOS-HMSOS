-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWPhaseCoord
public import TiltedIsing.External.Defs.KSWEta

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

def xi (χ : TorusPoint) (τ : ℂ) : ℝ :=
  let φ := phaseCoord (-χ.1)
  let ψ := phaseCoord (-χ.2)
  ‖jacobiTheta₂ ((φ : ℂ) * τ - ψ) τ *
    Complex.exp (Real.pi * Complex.I * τ * (φ : ℂ) ^ 2) / eta τ‖

end

end TiltedIsing.KSWDraft

end
