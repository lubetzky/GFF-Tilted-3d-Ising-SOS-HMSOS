-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWHessian
public import TiltedIsing.External.Defs.KSWTorusPoint
public import TiltedIsing.External.Defs.KSWUnitTorus
public import TiltedIsing.External.Defs.KSWTorusChart
public import TiltedIsing.External.Defs.KSWWellShaped
public import TiltedIsing.External.Defs.KSWPositiveNode
public import TiltedIsing.External.Defs.KSWShape
public import TiltedIsing.External.Defs.KSWTransformed
public import TiltedIsing.External.Defs.KSWCharacterGrid
public import TiltedIsing.External.Defs.KSWBulk
public import TiltedIsing.External.Defs.KSWXi
public import TiltedIsing.External.Defs.KSWNodeRatio
public import TiltedIsing.External.Defs.KSWNearestNode

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

/-- KSW Thm 1, pp. 975–976, Eqs. (3), (5)–(9), (31).
Fix the analytic torus function and its positive nodes (7), then the shape
bound, then the error constant and size threshold. The linear size is
`sqrt (det E)`, equivalent to the parameter in §6, pp. 1013–1014, Eq. (60) p. 1014.
The estimate is uniform in characters with positive distance `r` from
the node characters. This is the domain of the real logarithmic formula. -/
def Theorem1Statement : Prop :=
  ∀ (P : TorusPoint → ℝ) (m : ℕ) (zeros : Fin (m + 1) → TorusPoint)
    (H : Fin (m + 1) → Hessian),
    AnalyticOnNhd ℝ (P ∘ torusChart) Set.univ →
    Function.Injective zeros →
    (∀ p, unitTorus p → 0 ≤ P p ∧ (P p = 0 ↔ p ∈ Set.range zeros)) →
    (∀ j, positiveNode P (zeros j) (H j)) →
    ∀ C : ℝ, ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ (E : PeriodMatrix), wellShaped C E → D ≤ (E.det : ℝ) →
        ∀ χ, unitTorus χ → 0 < nearestNode E χ zeros →
          |Real.log (∏ p ∈ characterGrid E χ, P p) -
            (2 * (E.det : ℝ) * bulk P +
              ∑ j, 2 * Real.log (xi (nodeRatio E χ (zeros j)) (shape (transformed E (H j)))))|
            ≤ A / (Real.sqrt (E.det : ℝ) ^ (2 / 5 : ℝ) * nearestNode E χ zeros)

end

end TiltedIsing.KSWDraft

end
