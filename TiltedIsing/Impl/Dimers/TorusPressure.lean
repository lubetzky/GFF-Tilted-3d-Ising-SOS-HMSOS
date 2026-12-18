-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.ExternalAdapters

import Mathlib.Tactic

/-!
# Square-torus dimer pressure

The finite partition function below is the sum over all square-torus perfect matchings, with
side length `m = n + 3` as in the torus carrier. The limiting free pressure is the
logarithmic symbol integral at §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The positive dimer partition function on the square honeycomb torus of side `n + 3`.
Every summand is the product of its edge weights (§5.1 [`sec:fat-determinant`] and the square-torus carrier
definitions). -/
noncomputable def squareTorusPartitionFunction (n : ℕ)
    (w : LiquidHoneycombWeights) : ℝ :=
  ∑ M : SquareTorusOrientationMatching n, squareTorusMatchingWeight w M

/-- The finite-volume pressure term, normalized by the number `(n + 3)^2` of black vertices.
This is the sequence in the torus pressure asymptotic (§5.1 [`sec:fat-determinant`]). -/
noncomputable def squareTorusPressureTerm (n : ℕ) (w : LiquidHoneycombWeights) : ℝ :=
  (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ * Real.log (squareTorusPartitionFunction n w)

/-- The finite square-torus partition function is strictly positive, so its real logarithm is
defined in the ordinary real sense. -/
theorem squareTorusPartitionFunction_pos (n : ℕ) (w : LiquidHoneycombWeights) :
    0 < squareTorusPartitionFunction n w := by
  classical
  unfold squareTorusPartitionFunction
  have hconst : 0 < squareTorusMatchingWeight w (squareTorusConstantMatching n) :=
    squareTorusMatchingWeight_pos w (squareTorusConstantMatching n)
  have hle : squareTorusMatchingWeight w (squareTorusConstantMatching n) ≤
      ∑ M : SquareTorusOrientationMatching n, squareTorusMatchingWeight w M := by
    apply Finset.single_le_sum
    · intro M hM
      exact le_of_lt (squareTorusMatchingWeight_pos w M)
    · exact Finset.mem_univ _
  exact hconst.trans_le hle

/-- The finite-volume logarithm in `squareTorusPressureTerm` has a positive argument. -/
theorem squareTorusPartitionFunction_ne_zero (n : ℕ) (w : LiquidHoneycombWeights) :
    squareTorusPartitionFunction n w ≠ 0 :=
  ne_of_gt (squareTorusPartitionFunction_pos n w)

end TiltedIsing.Impl.Dimers

end

