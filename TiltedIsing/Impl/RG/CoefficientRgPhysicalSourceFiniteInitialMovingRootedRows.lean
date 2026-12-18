-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjectedLimit
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingQuotientMass

/-! # Rooted row bounds for the moving ultraviolet kernels

Both actual sampled rows retain the planar weighted mass. The
fast covariance carries the site gauge, which has unit modulus.
See the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

/-- Summing the moving finite covariance at a fixed site uses each
quotient displacement exactly once. -/
theorem torusFirstTrees_movingCovariance_weightedRow_eq
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (a : ℝ)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let Γ := torusFirstStepModePeriodLattice T
    let ix := (rgBerezinCoordinateIndex T).trans (torusFirstStepModeQuotientEquiv T)
    (∑ j, Real.exp (a * Real.sqrt (infraredTorusDistance Γ (ix i - ix j))) *
      ‖torusFirstTreesMovingSiteCovariance T y m i j‖) =
      firstStepTorusWeightedNorm Γ a (torusFirstStepMovingPeriodicRow T y m) := by
  intro Γ ix
  let sub : (HexCoord ⧸ Γ) ≃ (HexCoord ⧸ Γ) :=
    { toFun := fun x => ix i - x
      invFun := fun x => ix i - x
      left_inv := fun x => sub_sub_cancel _ _
      right_inv := fun x => sub_sub_cancel _ _ }
  have hnorm : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold firstStepTorusWeightedNorm
  apply Fintype.sum_equiv (ix.trans sub)
  intro j
  simp [torusFirstTreesMovingSiteCovariance, Γ, ix, sub, hnorm]

/-- The physical fast covariance and external multiplier satisfy the
class's weighted bounds uniformly in the torus, twist and root. -/
theorem torusFirstTrees_moving_weightedRows_le
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k) :
    let Γ := torusFirstStepModePeriodLattice T
    let ix := (rgBerezinCoordinateIndex T).trans (torusFirstStepModeQuotientEquiv T)
    let mf := movingFastCovarianceSymbol (sourceFastSetup F q)
    let ms := K.externalMultiplier q
    (∀ i, (∑ j, Real.exp (C.rowExponent * Real.sqrt (infraredTorusDistance Γ (ix i - ix j))) *
      ‖torusFirstTreesMovingSiteCovariance T y mf i j‖) ≤ C.rowMass) ∧
    firstStepTorusWeightedNorm Γ C.externalExponent (torusFirstStepMovingPeriodicRow T y ms) ≤
      C.externalMass := by
  intro Γ ix mf ms
  constructor
  · intro i
    rw [torusFirstTrees_movingCovariance_weightedRow_eq]
    refine (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
      (K.covariance.kernel q) mf ?_ C.rowExponent_pos.le (K.fastSpatialWeightedMass q).1 y).trans
      (K.fastSpatialWeightedMass q).2
    intro p _
    simp_rw [hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F q p
  · refine (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
      (K.externalKernel q) ms ?_ C.externalExponent_pos.le (K.external_summable q) y).trans
      (K.external_mass q)
    intro p hp
    simpa [ms, FirstStepFamilyData.externalKernelOfOrder] using
      K.externalKernelOfOrder_latticeFourier_of_periodicExternal q 0 firstParametersProfile
        hsmall hprofile p hp

end TiltedIsing.Impl.RG
