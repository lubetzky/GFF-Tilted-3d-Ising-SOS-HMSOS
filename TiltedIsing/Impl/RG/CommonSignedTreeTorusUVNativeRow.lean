-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalRow
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatStencilRows
import Mathlib.Tactic

/-! # Native weighted rows in the original finite coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

private theorem movingPeriodicRow_add
    (T : RGTorusShape) (y : Fin 3 → ℂ) (f g : ℝ × ℝ → ℂ) :
    torusFirstStepMovingPeriodicRow T y (fun k => f k + g k) =
      fun q => torusFirstStepMovingPeriodicRow T y f q +
        torusFirstStepMovingPeriodicRow T y g q := by
  funext q
  simp only [torusFirstStepMovingPeriodicRow, add_mul, Finset.sum_add_distrib, mul_add]

private theorem torusWeighted_add_le
    (T : RGTorusShape) (a : ℝ) (f g : HexCoord ⧸ torusFirstStepModePeriodLattice T → ℂ) :
    firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a (fun q => f q + g q) ≤
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a f +
        firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a g := by
  unfold firstStepTorusWeightedNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)

/-- Add the two local corrections to the outer row before
bounding the native stencil. The covariance and the distance in this
bound use the physical quotient before the twist character gauge. -/
theorem physicalTorusUVNativeStencil_row_le_of_localRows
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O) (j : Fin 2)
    (a M L : ℝ) (ha : 0 ≤ a)
    (houter : firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
      (torusFirstStepMovingPeriodicRow T y (movingFastCovarianceSymbol (sourceFastSetup F z))) ≤ M)
    (hloc : ∀ w, firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
      (torusFirstStepMovingPeriodicRow T y (fun k =>
        physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w
          (physicalTorusChartDifference k (O.shell.p w)))) ≤ L)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F z) O j
    (∑' v, torusFirstTreesStencilEdge (rgPeriodLattice T.basis) a
        (torusFirstTreesMovingPhysicalFastRow T y mf) x v) ≤
      12 * ENNReal.ofReal (Real.exp (a * Real.sqrt 2) * (M + 2*L)) := by
  intro mf
  let b := movingFastCovarianceSymbol (sourceFastSetup F z)
  let g (w : Fin 2) (k : ℝ × ℝ) := physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w
    (physicalTorusChartDifference k (O.shell.p w))
  let row := torusFirstStepMovingPeriodicRow T y
  let norm := firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
  have hm : mf = fun k => b k + (g 0 k + g 1 k) := by
    funext k
    exact (physicalTorusUVNativeFast_eq_add_localCorrections F z O hO j k).trans
      (congrArg (b k + ·) (Fin.sum_univ_two (fun w => g w k)))
  have hmass : norm (row mf) ≤ M + 2*L := calc
    _ ≤ norm (row b) + (norm (row (g 0)) + norm (row (g 1))) := by
      change norm (torusFirstStepMovingPeriodicRow _ _ mf) ≤ _
      rw [hm, movingPeriodicRow_add, movingPeriodicRow_add]
      exact (torusWeighted_add_le T a _ _).trans
        (add_le_add le_rfl (torusWeighted_add_le T a _ _))
    _ ≤ M + (L+L) := add_le_add houter (add_le_add (hloc 0) (hloc 1))
    _ = _ := by ring
  have hf := torusFirstTrees_stencilEdge_row_le (rgPeriodLattice T.basis) a ha
    (torusFirstTreesMovingPhysicalFastRow T y mf) x
  apply hf.trans
  rw [torusFirstTrees_movingPhysicalFastRow_weightedMass_eq]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _))) bot_le

end TiltedIsing.Impl.RG.Packet3

