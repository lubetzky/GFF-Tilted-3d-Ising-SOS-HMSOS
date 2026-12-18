-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

noncomputable def width : ℝ := Real.pi / 6

end TiltedIsing.Impl.Reference.GMT17NativeShell
