-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace TiltedIsing.Impl.RG
end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG

/-- `D_ω(p) = -i p₁ + ω p₂`. -/
def dirac (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  ⟨if ω then p.2 else -p.2, -p.1⟩

end TiltedIsing.Impl.Reference.GMT17NativeShell
