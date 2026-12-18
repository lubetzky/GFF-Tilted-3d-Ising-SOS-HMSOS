-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellBump
public import TiltedIsing.External.Defs.GMT17NativeShellClip

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

/-- Appendix C's normalized integral, in units of the transition width. -/
noncomputable def cdf (x : ℝ) : ℝ :=
  (∫ t in (-1 : ℝ)..clip x, bump t) / (∫ t in (-1 : ℝ)..1, bump t)

end TiltedIsing.Impl.Reference.GMT17NativeShell
