-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.SquareTorusConstantMatching
public import TiltedIsing.External.Defs.SquareTorusMatchingWeight
public import TiltedIsing.External.Defs.SquareTorusOrientationMatchingFintype
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.PlaneOrientationWeight

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The positive free square-torus law on plane-periodic lifts, obtained by normalizing the
Boltzmann weights `∏_{black q} w_{orientation(q)}` over all torus matchings. This is the
unconditioned torus Boltzmann law `μ_n` of KOS06, §2.2.2, p. 1025, with edge energy
`E(e) = -log w(e)`. -/
noncomputable def freeSquareTorusPMF (n : ℕ) (w : LiquidHoneycombWeights) :
    PMF (SquareTorusOrientationMatching n) := by
  classical
  let weight : SquareTorusOrientationMatching n → ENNReal :=
    fun M => ENNReal.ofReal (squareTorusMatchingWeight w M)
  exact PMF.normalize weight
    (by
      have squareTorusMatchingWeight_pos {n : ℕ} (w : LiquidHoneycombWeights)
          (M : SquareTorusOrientationMatching n) : 0 < squareTorusMatchingWeight w M := by
        unfold squareTorusMatchingWeight
        apply Finset.prod_pos
        · intro q hq
          have hpos : ∀ i : Fin 3, 0 < planeOrientationWeight w i := by
            intro i
            fin_cases i <;> simp [planeOrientationWeight, w.a_pos, w.b_pos, w.c_pos]
          exact hpos (M.val (q, true))
      rw [tsum_fintype]
      apply ne_of_gt
      have hterm : 0 < weight (squareTorusConstantMatching n) := by
        change 0 < ENNReal.ofReal
          (squareTorusMatchingWeight w (squareTorusConstantMatching n))
        exact ENNReal.ofReal_pos.mpr
          (squareTorusMatchingWeight_pos w (squareTorusConstantMatching n))
      have hle : weight (squareTorusConstantMatching n) ≤ ∑ M, weight M :=
        Finset.single_le_sum (fun M hM => by simp) (Finset.mem_univ _)
      exact hterm.trans_le hle)
    (by
      rw [tsum_fintype]
      apply (ENNReal.sum_ne_top).2
      intro M hM
      exact ENNReal.ofReal_ne_top)

end TiltedIsing.Impl.Dimers

end
