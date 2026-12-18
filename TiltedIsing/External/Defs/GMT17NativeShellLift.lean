-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativeCutoffLift

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell Set TiltedIsing.Impl.RG

/-- Central lift of the shell multiplier in (2.35)–(2.36). -/
noncomputable def shellLift (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  cutoffLift j p - cutoffLift (j + 1) p

end TiltedIsing.Impl.Reference.GMT17Native
