-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneCovariance

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- The normalized zero-mass line (6.43)–(6.45), pp. 52–53.
The factor 1/2 is the one in (6.4), p. 46, and (6.43).
The inputs are unphased Majorana legs in the relative chart.
The fields in (6.58) are already expressed in these normalized units. -/
noncomputable def dressedLine (j : ℕ) (z : ℝ) : Leg → Leg → ℂ :=
  planeCovariance j (z : ℂ)

end TiltedIsing.Impl.Reference.GMT17Printed
