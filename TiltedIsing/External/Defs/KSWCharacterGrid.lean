-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWPhase
public import TiltedIsing.External.Defs.KSWPhaseCoord
public import TiltedIsing.External.Defs.KSWRealPeriod

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

/-- Equation (6), with the kernel of the character map listed by residues modulo `det E`.
The translation solves the inhomogeneous character equations using principal arguments. -/
def characterGrid (E : PeriodMatrix) (χ : TorusPoint) : Finset TorusPoint :=
  let d := E.det.natAbs
  let shifts := (realPeriod E)⁻¹ *ᵥ ![phaseCoord χ.1, phaseCoord χ.2]
  ((Finset.univ : Finset (Fin d × Fin d)).filter fun t =>
      (d : ℤ) ∣ E 0 0 * (t.1 : ℤ) + E 0 1 * (t.2 : ℤ) ∧
      (d : ℤ) ∣ E 1 0 * (t.1 : ℤ) + E 1 1 * (t.2 : ℤ)).image fun t =>
    (phase (shifts 0 + (t.1 : ℝ) / d), phase (shifts 1 + (t.2 : ℝ) / d))

end

end TiltedIsing.KSWDraft

end
