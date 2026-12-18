-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG

noncomputable def sineMomentum (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin p.1, Real.sin p.2)

end TiltedIsing.Impl.Reference.GMT17NativeShell
