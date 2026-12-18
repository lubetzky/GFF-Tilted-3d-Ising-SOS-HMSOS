-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeCutoffLift
public import TiltedIsing.External.Defs.GMT17NativeShellLift
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- Domain of the dressing division in (6.43)–(6.45), pp. 52–53.
The multiplier needs this division where the shell is active. -/
def dressingDefined (j : ℕ) (z : ℝ) : Prop :=
  ∀ p : Momentum, shellLift j p ≠ 0 → 1 + z * cutoffLift j p ≠ 0

end TiltedIsing.Impl.Reference.GMT17Printed
