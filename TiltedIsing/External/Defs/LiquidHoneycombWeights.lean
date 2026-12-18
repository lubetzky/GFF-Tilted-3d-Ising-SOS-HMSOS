-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped BigOperators

/-- Positive liquid honeycomb weights, normalized by their maximum. The strict triangle
inequalities are the nondegeneracy convention in §5.1 [`sec:fat-determinant`]. -/
structure LiquidHoneycombWeights where
  a : ℝ
  b : ℝ
  c : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  a_lt : a < b + c
  b_lt : b < a + c
  c_lt : c < a + b
  max_eq_one : max a (max b c) = 1

end TiltedIsing.Impl.RG

end
