-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- The factor (1+zₕ)^(-n/2) for n = 2(d+1), from (6.46) and
(6.49), pp. 53–54, in the fields normalized at the outgoing scale. -/
noncomputable def rescaleEven (z : ℝ) (d : ℕ) : ℂ :=
  (((1 + z : ℝ) : ℂ) ^ (d + 1))⁻¹

end TiltedIsing.Impl.Reference.GMT17Printed
