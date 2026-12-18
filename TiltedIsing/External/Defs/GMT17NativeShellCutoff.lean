-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellTheta
public import TiltedIsing.External.Defs.GMT17NativeShellWidth
public import TiltedIsing.External.Defs.MomentumNorm

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

/-- `χ_h(p)=χ(2^{-h}p)` on the central lift, with `h=-J`. -/
noncomputable def cutoff (J : ℕ) (p : ℝ × ℝ) : ℝ :=
  theta width ((2 : ℝ) ^ J * momentumNorm p)

end TiltedIsing.Impl.Reference.GMT17NativeShell
