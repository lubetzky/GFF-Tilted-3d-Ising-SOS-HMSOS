-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- The signed discrete integral from `0` to an integer endpoint. -/
def integerIntegral (f : ℤ → ℤ) (z : ℤ) : ℤ :=
  z.inductionOn' 0 0 (fun k _ v => v + f k) (fun k _ v => v - f (k - 1))

end TiltedIsing.Impl.Lozenge

end
