-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellCutoff
public import TiltedIsing.External.Defs.GMT17NativeTopLift

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell Set TiltedIsing.Impl.RG

/-- Central lift of the cutoff used by the shell integral, with h = −j. -/
noncomputable def cutoffLift : ℕ → (ℝ × ℝ) → ℝ
  | 0 => topLift
  | j + 1 => GMT17NativeShell.cutoff (j + 1)

end TiltedIsing.Impl.Reference.GMT17Native
