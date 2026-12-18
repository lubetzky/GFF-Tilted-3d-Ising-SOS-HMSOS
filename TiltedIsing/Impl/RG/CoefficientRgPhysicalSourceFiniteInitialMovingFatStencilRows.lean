-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedRows
public import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingQuotientMass
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates

/-! # Uniform contraction majorant of the moving finite ultraviolet step

The physical quotient metric controls both orientations of each
three-direction stencil (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The ordinary moving physical displacement row, in the coordinate
system of the source supports and the entropy patches. -/
@[expose] noncomputable def torusFirstTreesMovingPhysicalFastRow
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (x : HexCoord ⧸ rgPeriodLattice T.basis) : ℂ :=
  torusFirstStepModeGauge y *
    torusFirstStepMovingPeriodicRow T y m (torusFirstStepModeQuotientEquiv T x)

/-- Reindexing the absolute weighted mass into physical coordinates
preserves it, including the unit mode gauge. -/
theorem torusFirstTrees_movingPhysicalFastRow_weightedMass_eq
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (a : ℝ) :
    firstStepTorusWeightedNorm (rgPeriodLattice T.basis) a
      (torusFirstTreesMovingPhysicalFastRow T y m) =
    firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
      (torusFirstStepMovingPeriodicRow T y m) := by
  classical
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold firstStepTorusWeightedNorm
  apply Fintype.sum_equiv (torusFirstStepModeQuotientEquiv T).toEquiv
  intro x
  simp only [torusFirstTreesMovingPhysicalFastRow, norm_mul, hg, one_mul]
  have hx : (torusFirstStepModeQuotientEquiv T).toEquiv x = torusFirstStepModeQuotientEquiv T x := rfl
  rw [hx, torusFirstStep_modeDistance_eq]

/-- The symmetric contraction majorant for every moving fast column
has a common row mass on the physical quotient, before the torus,
twist and moving parameter are chosen. -/
theorem torusFirstTrees_movingStencilEdge_row_le_of_class
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (a : ℝ) (ha : 0 ≤ a) (haC : a ≤ C.rowExponent) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let m := movingFastCovarianceSymbol (sourceFastSetup F p)
    (∑' z, torusFirstTreesStencilEdge (rgPeriodLattice T.basis) a
      (torusFirstTreesMovingPhysicalFastRow T y m) x z) ≤
      12 * ENNReal.ofReal (Real.exp (a * Real.sqrt 2) * C.rowMass) := by
  intro m
  let Γ := rgPeriodLattice T.basis
  let Γm := torusFirstStepModePeriodLattice T
  let g := torusFirstTreesMovingPhysicalFastRow T y m
  let row := torusFirstStepMovingPeriodicRow T y m
  have hmass : firstStepTorusWeightedNorm Γm C.rowExponent row ≤ C.rowMass := by
    refine (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
      (K.covariance.kernel p) m ?_ C.rowExponent_pos.le (K.fastSpatialWeightedMass p).1 y).trans
      (K.fastSpatialWeightedMass p).2
    intro k _
    simp_rw [hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F p k
  have hsmall : firstStepTorusWeightedNorm Γ a g ≤ C.rowMass := by
    rw [torusFirstTrees_movingPhysicalFastRow_weightedMass_eq]
    apply le_trans _ hmass
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haC (Real.sqrt_nonneg _))) (norm_nonneg _)
  refine (torusFirstTrees_stencilEdge_row_le Γ a ha g x).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg _))) bot_le

end TiltedIsing.Impl.RG
