-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import TiltedIsing.External.Defs.GMT17NativeBondPrefactor
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The signed contour coefficient in (2.48), (2.50)–(2.52), pp. 19–20. -/
noncomputable def BareEndpoint.activity (a : ℝ) : BareEndpoint → ℂ
  | .plaquette => (2 * (Real.exp a - 1 : ℝ) : ℂ)
  | .contour b k => (-1 : ℂ) ^ (k + 3) * ((Real.exp a - 1 : ℝ) : ℂ) ^ (k + 2) *
      bondPrefactor b ^ (k + 3)

end TiltedIsing.Impl.Reference.GMT17Printed
