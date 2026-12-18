-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellTheta
public import TiltedIsing.External.Defs.GMT17NativeShellWidth

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell
end TiltedIsing.Impl.Reference.GMT17NativeShell

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell Set TiltedIsing.Impl.RG

/-- The one-coordinate lift of the top cutoff of (C.2). -/
noncomputable def topFactor : ℝ → ℝ := theta width

end TiltedIsing.Impl.Reference.GMT17Native
