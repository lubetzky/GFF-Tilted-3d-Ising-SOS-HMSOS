-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

/-- Appendix C's density in the coordinate `t/ε`, extended by zero. -/
noncomputable def bump (t : ℝ) : ℝ := expNegInvGlue (1 - t ^ 2)

end TiltedIsing.Impl.Reference.GMT17NativeShell
