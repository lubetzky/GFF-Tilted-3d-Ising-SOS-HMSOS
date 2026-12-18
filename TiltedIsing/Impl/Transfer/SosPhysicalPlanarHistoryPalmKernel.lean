-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryApproximation
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusCoding
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryFiberLaw

/-! # Coded SOS history kernels after horizontal-face conditioning

The actual window event has the same conditional fiber
error as the unconditioned code; its joint error is multiplied by the
probability of the retained reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

local instance palmKernelQuotientEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Comparison of the actual horizontal-face-conditioned Gibbs mass at
a retained reference and the coded planar kernel on the same chart.
The reference mass multiplies the original source locality error. -/
theorem sosPhysicalConditionedHistoryCodeKernel_error
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : ∀ M : RootingVolumeTorusTiling n a b,
      SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ center)
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) center ≤ ρ+1)
    (M : RootingVolumeTorusTiling n a b)
    (hM : hmsosPhysicalReferenceEdgeField M (blackVertex 0, whiteVertex 0) = true)
    (E : Set SosPlanarHistoryObservation) :
    let A' := A.image (quotientHex (diagonalLattice n a b))
    let decorate := sosPhysicalRadiusHistoryDecoration B charts A'
    let P := (conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβpos (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm))
      (physicalPalmCylinder SosPlanarHistoryObservation) :
      Measure (PhysicalPalmDiagonalData SosPlanarHistoryObservation))
    let m := P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ)
    let C := charts M
    let hex : ∃ ψ : PlanarFootprintReference, (C.tiles : Set _) ⊆ ψ.tiling :=
      ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
        C.inReference⟩
    let K := (sosPlanarHistoryCodeKernel hβ B C.tiles hex A).map SosPlanarHistoryObservation.ofCodes
    |P.real ({hmsosPhysicalReferenceEdgeField M} ×ˢ E) - m * (K.toMeasure E).toReal| ≤
      m * sosPhysicalImageLocalTV B hβ' A' (flatTorusProjection n a b center) ρ M := by
  dsimp only
  let C := charts M
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  let A' := A.image (quotientHex (diagonalLattice n a b))
  let decorate := sosPhysicalRadiusHistoryDecoration B charts A'
  have h := sosPhysicalCompleteHistoryCodeKernel_error B φ hφ C.tiles C.inReference center
    (ρ+1) C.tileMargin C.bounded C.geometry C.box C.large hβ hβ' A hA E
  dsimp only at h
  have hproj :
      @Finset.image _ _ (Classical.decEq (PeriodicTile n a b)) (projectPeriodicTile n a b) C.tiles =
        sosReferenceRadiusTiles φ (flatTorusProjection n a b center) ρ :=
    (congrArg (fun i => @Finset.image _ (PeriodicTile n a b) i (projectPeriodicTile n a b) C.tiles)
      (Subsingleton.elim _ _)).trans C.projects
  rw [hproj, sosAllowedComponentTypes_referenceRadiusTiles] at h
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  let P : Measure (PhysicalPalmDiagonalData SosPlanarHistoryObservation) :=
    conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβpos (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm))
      (physicalPalmCylinder SosPlanarHistoryObservation)
  let X : Set ((HexVertex × HexVertex) → Bool) := {hmsosPhysicalReferenceEdgeField M}
  let F := (sosCompleteHistoryPMF B φ hφ hβ').map (fun h => decorate ⟨M,h⟩)
  let K := (sosPlanarHistoryCodeKernel hβ B C.tiles
    ⟨planarHistory_reference φ hφ, C.inReference⟩ A).map SosPlanarHistoryObservation.ofCodes
  have hf : P (X ×ˢ E) = P (X ×ˢ Set.univ) * F.toMeasure E :=
    sosPhysicalConditionedDiagonalMeasure_referenceFiber β hβpos B hβ' decorate M hM E hE
  change |(P (X ×ˢ E)).toReal - (P (X ×ˢ Set.univ)).toReal * (K.toMeasure E).toReal| ≤
    (P (X ×ˢ Set.univ)).toReal * sosPhysicalImageLocalTV B hβ' A'
      (flatTorusProjection n a b center) ρ M
  rw [hf, ENNReal.toReal_mul, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

end
end TiltedIsing.Impl.Transfer
end
