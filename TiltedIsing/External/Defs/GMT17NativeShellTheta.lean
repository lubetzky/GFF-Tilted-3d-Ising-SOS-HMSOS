-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellCdf

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

/-- Appendix C's `θ_ε`, with `F_ε(x) = cdf (x/ε)`. -/
noncomputable def theta (ε x : ℝ) : ℝ :=
  cdf ((x + Real.pi / 2) / ε) * cdf ((-x + Real.pi / 2) / ε)

end TiltedIsing.Impl.Reference.GMT17NativeShell
