-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.KSWPeriodMatrix
public import TiltedIsing.External.Defs.KSWRowSq

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics
open scoped BigOperators Matrix Classical Topology ContDiff

noncomputable section

/-- KSW (5), p. 975. Both squared row lengths are comparable to the determinant. -/
def wellShaped (C : ℝ) (E : PeriodMatrix) : Prop :=
  0 < E.det ∧ ∀ i, rowSq E i ≤ C * E.det ∧ (E.det : ℝ) ≤ C * rowSq E i

end

end TiltedIsing.KSWDraft

end
