-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The physical first-step witness as an anchored marked seed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical RG.FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 5.46 [`prop:witness-first-integration`]. The literal marked witness
coefficient is obtained from the balanced first-step representative
on the physical cutoff. The same ultraviolet log summability as in
the zero-source sampled prefix proves the fast partial moment is a
unit. The supplied anchored bound passes to the exact representative
with its original constant, including at singular twists. -/
theorem witnessMovingSeed_eq_physicalInsertion_of_anchoredBound
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (a c q : ℝ) (hc : 0 < c)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let cov := witnessMovingPhysicalSiteCovariance T F z y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional cov) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let K := witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out
    singleInsertionNorm out a c x K ≤ q →
    let Q := ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1)
      (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out) K
    HasBalancedMovingInsertionRepresentative cut y F z a c x Q q ∧
      witnessMovingUnnormalizedInsertion D β ξ T hT cut.cutoff.weights y F z Q =
        witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y := by
  intro V cov moment hsum K hn Q
  have hunit : IsUnit (externalCovarianceFunctional cov (NormedSpace.exp V)) := by
    rw [← firstSourceGaussian_exp_log_of_coordinates cov V hsum]
    let +nondep : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.isUnit_exp _
  exact ⟨⟨n, out, K, rfl,
      witnessMovingUnitSpatialKernel_colourBalanced D marked β hβ ξ hξ T hT x s hs F z cut y c out, hn⟩,
    witnessMovingUnnormalizedInsertion_eq_witnessBerezin_of_plateau_and_unit
      D marked β hβ ξ hξ T hT x s hs F z cut y hy c hc.ne' hw out hplateau hunit⟩

end TiltedIsing.Impl.Transfer
