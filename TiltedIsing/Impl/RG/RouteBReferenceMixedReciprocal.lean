-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedCutoff
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import Mathlib.Tactic

/-! # No reciprocal alias at a mixed-sampled incoming vertex -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- A nonzero reciprocal transfer cannot enter through an field
root, even when the tail includes sources with independent radii. -/
theorem routeB_sampling_pinned_hasSum_zero_of_reciprocal
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (d : Fin (n+1) → ℝ)
    (hd : ∀ i, 0 < d i) (hπ : ∀ i, 2 * d i < Real.pi)
    (hroot : d 0 = jetEnlargedSamplingRadius D j)
    (q : Fin (n+1) → ℝ × ℝ) (hq0 : ‖q 0‖ ≤ d 0)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let k (i : Fin (n+1)) := shellInverseFourierInterpolation (jetCircularSamplingCutoff (d i))
    HasSum (fun y : RGAnchoredPositionTuple n => routeB_slotSample k μ y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) 0 := by
  intro k
  let Q : Fin (n+1) → ℝ × ℝ := Fin.cons (-(∑ i : Fin n, q i.succ)) (fun i => q i.succ)
  have hQ (i : Fin n) : Q i.succ = q i.succ := Fin.cons_succ _ _ _
  have hsum : ∑ i, Q i = 0 := by
    simp only [Fin.sum_univ_succ, hQ, Q, Fin.cons_zero, neg_add_cancel]
  obtain ⟨hF, hread⟩ := routeB_sampling_pinned_fourier D j n d hd hπ hroot Q
    (fun i => hQ i ▸ hq i) hsum μ hpin
  have hCut : jetCircularSamplingCutoff (d 0) (Q 0) = 0 := by
    by_contra hnon
    have hs := infraredExternalCutoffProfile_support
      (show (d 0)⁻¹ • Q 0 ∈ Function.support
        (fun v => (infraredExternalCutoffProfile v : ℂ)) from hnon)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hd 0))] at hs
    have hb : ‖Q 0‖ ≤ 2 * d 0 := by
      simpa only [mul_comm 2 (d 0)] using (inv_mul_le_iff₀ (hd 0)).mp hs
    apply hne (reciprocalMomentum_eq_zero_of_norm_lt hrec ?_)
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans_lt ?_
    have ht : ‖∑ i : Fin n, q i.succ‖ ≤ 2 * d 0 := by
      simpa only [Q, Fin.cons_zero, norm_neg] using hb
    linarith [Real.pi_pos, hπ 0]
  have hzero := hread.trans (by rw [Fin.prod_univ_succ, hCut, zero_mul, zero_mul])
  have ht (y : RGAnchoredPositionTuple n) :
      (∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (y.val i))) =
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, y.property]
    simp only [hQ, o4WardSamplingPhase, rgIntegerDisplacement, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero, momentumPairing, mul_zero, add_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul]
  have H := hzero ▸ hF.hasSum
  simpa only [ht] using H

end TiltedIsing.Impl.RG
