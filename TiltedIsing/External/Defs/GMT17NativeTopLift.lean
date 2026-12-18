-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativeTopFactor

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell Set TiltedIsing.Impl.RG

/-- The central product lift of (C.2). -/
noncomputable def topLift (p : ℝ × ℝ) : ℝ := topFactor p.1 * topFactor p.2

end TiltedIsing.Impl.Reference.GMT17Native
