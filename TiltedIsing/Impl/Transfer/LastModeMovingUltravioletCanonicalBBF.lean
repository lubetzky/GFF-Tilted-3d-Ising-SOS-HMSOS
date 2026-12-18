-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingPatchCovariance
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import TiltedIsing.Impl.RG.TorusFirstTreesSelectedSupportBound

/-! # Canonical BBF expansion for the moving vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The zero-source coefficient of the physical moving cumulant on a
canonical projected tuple has the explicit word phases of the
comparison with the planar vacuum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_canonicalCoordinate_eq_bbfSum
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
      (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
        (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v))) =
      (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (coef v / (K v).det)) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (e ∘ label) ∅ := by
  intro n P ST K C e words label idx hdet
  let phase v := (-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)
  have h := witnessMovingSiteCumulant_eq_smul_of_wordPhase D F z y rB rW out P ST phase
    (fun v => torusFirstStep_projectedWord_phase T L M (p v) (hi v)
      (torusFirstTreesPhysicalSiteVector T D y rB rW out)) coef
  rw [h, torusFirstTrees_connectedCumulant_selectedColumns K _ coef _ hdet,
    map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion e,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  simp only [phase, Finset.prod_mul_distrib, mul_assoc]
  rfl

end TiltedIsing.Impl.Transfer
