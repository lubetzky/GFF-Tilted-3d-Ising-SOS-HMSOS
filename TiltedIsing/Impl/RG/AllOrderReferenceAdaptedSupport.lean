-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceCoordinates
public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
import Mathlib.Tactic

/-!
# The actual adapted cutoff and the physical support radius

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]: R = 2s₀‖A⁻¹‖ uses the Euclidean operator norm, not the sup norm
on the repository's pair coordinate carrier. This module makes that conversion explicit.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set
open scoped SchwartzMap FourierTransform

/-- Conversion between the repository's momentum pair and its Euclidean metric. -/
noncomputable def referencePairCoordinates : ReferenceSamplingPlane ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The source linear coordinate change A, with its genuine Euclidean operator norm. -/
noncomputable def referenceEuclideanA (C : AdaptedCutoffConvention) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  referencePairCoordinates.trans
    ((ContinuousLinearEquiv.ofBijective C.A
      (LinearMap.ker_eq_bot.mpr C.A_bijective.1)
      (LinearMap.range_eq_top.mpr C.A_bijective.2)).trans referencePairCoordinates.symm)

/-- The radius R of the support of every reference propagator in physical quasi-momenta
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
noncomputable def referencePhysicalSupportRadius (C : AdaptedCutoffConvention) : ℝ :=
  2 * C.s0.1 * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖

/-- The adapted outer cutoff, in cycles-per-lattice-unit coordinates. -/
noncomputable def referenceAdaptedFrequencyCutoff (C : AdaptedCutoffConvention)
    (p : ReferenceSamplingPlane) : ℝ :=
  adaptedDispersionCutoff C 0 (referencePairCoordinates ((2 * Real.pi) • p))

/-- The Euclidean norm in these coordinates is exactly the repository's momentum radius. -/
theorem referencePairCoordinates_norm (q : ReferenceSamplingPlane) :
    momentumNorm (referencePairCoordinates q) = ‖q‖ := by
  simp [referencePairCoordinates, momentumNorm, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- The normalized adapted cutoff vanishes outside the ball of radius R/(2π).
This is derived from χ's outer plateau and A⁻¹'s operator norm, rather than imposed
as an additional bound on the reference covariance. -/
theorem referenceAdaptedFrequencyCutoff_support (C : AdaptedCutoffConvention)
    (g : ReferenceSamplingPlane → ℂ) :
    Function.support (fun p => (referenceAdaptedFrequencyCutoff C p : ℂ) * g p) ⊆
      Metric.closedBall 0 (referencePhysicalSupportRadius C / (2 * Real.pi)) := by
  intro p hp
  have hchi : referenceAdaptedFrequencyCutoff C p ≠ 0 := by
    intro hz
    exact hp (by simp [hz])
  let B := referenceEuclideanA C
  let q := referencePairCoordinates ((2 * Real.pi) • p)
  have hA : C.A q = referencePairCoordinates (B ((2 * Real.pi) • p)) := by
    simp [B, q, referenceEuclideanA]
  have hr : momentumNorm (C.A q) < 2 * C.s0.1 := by
    by_contra h
    have hs : 0 < C.s0.1 := C.s0.property
    have hz := C.chi_zero ((C.A q).1 / C.s0.1, (C.A q).2 / C.s0.1)
      (by rw [momentumNorm_div _ _ hs]; exact (le_div_iff₀ hs).mpr (by linarith))
    apply hchi
    simpa [referenceAdaptedFrequencyCutoff, adaptedDispersionCutoff, q] using hz
  rw [hA, referencePairCoordinates_norm, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hr
  have hK : 0 ≤ ‖B.symm.toContinuousLinearMap‖ := norm_nonneg _
  have hinv : ‖p‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B p‖ := by
    simpa using B.symm.toContinuousLinearMap.le_opNorm (B p)
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  change ‖p‖ * (2 * Real.pi) ≤ 2 * C.s0.1 * ‖B.symm.toContinuousLinearMap‖
  nlinarith [mul_le_mul_of_nonneg_left hr.le hK,
    mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 2 * Real.pi)]

/-- The manuscript's single smallness condition is exactly the fixed-degree no-alias
condition; it contains neither the perturbative order nor a graph-size constant. -/
theorem referenceAdapted_noAliasCondition (C : AdaptedCutoffConvention)
    (hsmall : 8 * C.s0.1 * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ <
      2 * Real.pi) :
    0 ≤ referencePhysicalSupportRadius C ∧
      4 * referencePhysicalSupportRadius C < 2 * Real.pi := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) C.s0.property.le) (norm_nonneg _)
  · unfold referencePhysicalSupportRadius
    nlinarith [hsmall]

end TiltedIsing.Impl.RG

