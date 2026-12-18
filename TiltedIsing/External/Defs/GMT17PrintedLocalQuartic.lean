-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Basic
public import TiltedIsing.External.Defs.GMT17PrintedAction
public import TiltedIsing.External.Defs.GMT17PrintedLocalQuarticSymbol
public import TiltedIsing.External.Defs.GMT17PrintedProbe
public import TiltedIsing.External.Defs.GMT17PrintedTorusPairing

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- The normalized local quartic endpoint of (6.47), (6.51), pp. 53–54.
It is evaluated on tests after eliminating the periodic conserving delta. -/
noncomputable def localQuartic (j : ℕ) (w : ℝ) : Action j
  | 0, _ => 0
  | 1, q => torusPairing q (localQuarticSymbol w q.color)
  | _ + 2, _ => 0

end TiltedIsing.Impl.Reference.GMT17Printed
