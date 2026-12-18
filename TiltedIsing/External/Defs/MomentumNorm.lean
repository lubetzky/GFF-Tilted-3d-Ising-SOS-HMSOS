-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Euclidean norm of the two momentum coordinates, shared by the determinant and shell
conventions (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def momentumNorm (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

end TiltedIsing.Impl.RG
