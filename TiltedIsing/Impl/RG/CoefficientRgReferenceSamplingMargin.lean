-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # The chart margin for graphwise reference sampling -/

public section

namespace TiltedIsing.Impl.RG

/-- The sampler's physical chart margin gives the four-line
Euclidean support condition used in all-order reference sampling
(Lemma 5.19 [`lem:all-order-reference-sampling`]). The orientation proof is the one used to construct
the reference cutoff convention. -/
theorem coefficientRgReferenceSamplingMargin_of_adaptedCutoff
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) :
    8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi := by
  let C := D.cutoffConvention hdet
  let E := referencePairCoordinates.trans Complex.equivRealProdCLM.symm
  have hnorm (q : ReferenceSamplingPlane) : ‖E q‖ = ‖q‖ := by
    rw [← referencePairCoordinates_norm q, ← jetKernelOneStep_momentumNorm (E q)]
    have he : ((E q).re, (E q).im) = referencePairCoordinates q :=
      Complex.equivRealProdCLM.apply_symm_apply _
    rw [he]
  have hconj (q : ReferenceSamplingPlane) :
      referencePairCoordinates (referenceEuclideanA C q) = D.A (referencePairCoordinates q) := by
    simp [referenceEuclideanA, C, AdaptedInfraredCutoffData.cutoffConvention]
  have hinv (q : ReferenceSamplingPlane) :
      E ((referenceEuclideanA C).symm q) = jetAdaptedMomentumInverse D (E q) := by
    apply Complex.equivRealProdCLM.injective
    have he (u : ReferenceSamplingPlane) :
        Complex.equivRealProdCLM (E u) = referencePairCoordinates u :=
      Complex.equivRealProdCLM.apply_symm_apply _
    change referencePairCoordinates ((referenceEuclideanA C).symm q) =
      Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm
        (D.A.symm (Complex.equivRealProdCLM (E q))))
    rw [Complex.equivRealProdCLM.apply_symm_apply, he]
    apply D.A.injective
    rw [D.A.apply_symm_apply, ← hconj, ContinuousLinearEquiv.apply_symm_apply]
  have hB : ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ ≤
      ‖jetAdaptedMomentumInverse D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro q
    change ‖(referenceEuclideanA C).symm q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * ‖q‖
    rw [← hnorm ((referenceEuclideanA C).symm q), hinv, ← hnorm q]
    exact (jetAdaptedMomentumInverse D).le_opNorm (E q)
  have hsmall := jetF54SamplingKernel_valid D 0
  change 2 * (max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell 0)) <
    Real.pi at hsmall
  have hs : infraredScale D.shell 0 = D.shell.dStar.val := by simp [infraredScale]
  rw [hs] at hsmall
  change 8 * D.shell.dStar.val * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ < _
  calc
    _ ≤ 8 * D.shell.dStar.val * max 1 ‖jetAdaptedMomentumInverse D‖ :=
      mul_le_mul_of_nonneg_left (hB.trans (le_max_right _ _))
        (mul_nonneg (by norm_num) D.shell.dStar.property.le)
    _ = 2 * (2 * (max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * D.shell.dStar.val))) := by ring
    _ < _ := mul_lt_mul_of_pos_left hsmall (by norm_num)

end TiltedIsing.Impl.RG
