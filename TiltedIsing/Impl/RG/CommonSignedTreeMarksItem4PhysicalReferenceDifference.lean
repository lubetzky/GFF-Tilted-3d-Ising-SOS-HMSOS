-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Causal ratio differences for the actual reference scalar -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Set Weak51
open scoped BigOperators

private theorem item4Physical_referenceRatio_difference_of_coordinate_bounds
    {I : Type*} [Fintype I] [DecidableEq I] (f : ((I → ℂ) × (I → ℂ)) → ℂ)
    (q z z' : I → ℂ) {r : ℝ} (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r)
    (B : I → ℝ)
    (hF : ∀ w ∈ ball (0 : I → ℂ) r, DifferentiableAt ℂ f (q, w))
    (hMark : ∀ w ∈ ball (0 : I → ℂ) r, ∀ k,
      ‖fderiv ℂ f (q, w) (0, Pi.single k 1)‖ ≤ B k) :
    ‖f (q, z') - f (q, z)‖ ≤ ∑ k, B k * ‖z' k - z k‖ := by
  let v := z' - z
  let U (t : ℂ) : (I → ℂ) × (I → ℂ) := (q, z + t • v)
  let S := segment ℝ (0 : ℂ) 1
  have hIn (t : ℂ) (ht : t ∈ S) : (U t).2 ∈ ball (0 : I → ℂ) r := by
    obtain ⟨a, b, ha, hb, hab, hvalue⟩ := ht
    have ht' : b • (1 : ℂ) = t := by
      simpa only [smul_zero, zero_add] using hvalue
    have he : (U t).2 = a • z + b • z' := by
      have ha' : a = 1 - b := by linarith
      change z + t • (z' - z) = _
      rw [← ht', smul_assoc, one_smul, ha', sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact convex_ball (0 : I → ℂ) r hz hz' ha hb hab
  have hPath (t : ℂ) : HasDerivAt U (0, v) t := by
    have h := ((hasDerivAt_id t).smul_const v).const_add z
    exact (hasDerivAt_const t q).prodMk (by simpa only [id_eq, one_smul] using h)
  have hDeriv (t : ℂ) (ht : t ∈ S) :
      HasDerivAt (fun u => f (U u)) (fderiv ℂ f (U t) (0, v)) t :=
    (hF (U t).2 (hIn t ht)).hasFDerivAt.comp_hasDerivAt t (hPath t)
  have hv : (0, v) = ∑ k : I, v k • ((0 : I → ℂ), Pi.single k (1 : ℂ)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      exact pi_eq_sum_univ' v
  have hNorm (t : ℂ) (ht : t ∈ S) : ‖fderiv ℂ f (U t) (0, v)‖ ≤ ∑ k, B k * ‖v k‖ := by
    rw [hv, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMark (U t).2 (hIn t ht) k) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hDeriv t ht).hasDerivWithinAt) hNorm
    (convex_segment (0 : ℂ) 1) (left_mem_segment ℝ (0 : ℂ) 1) (right_mem_segment ℝ (0 : ℂ) 1)
  have hU₀ : U 0 = (q, z) := by simp [U]
  have hU₁ : U 1 = (q, z') := by
    change (q, z + (1 : ℂ) • (z' - z)) = (q, z')
    rw [one_smul]
    exact congrArg (fun w => (q, w)) (by abel)
  simpa only [hU₀, hU₁, sub_zero, norm_one, mul_one, v, Pi.sub_apply] using h

/-- Vary only the ratio prefix in the actual packet scalar. Each input
ratio is charged with its own memory factor and two quartic activities. -/
theorem physicalItem4_referenceRatio_difference_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ → ∀ J (q z z' : Fin (J + 1) → ℂ),
            ‖q‖ < 4 * e → ‖z‖ < η → ‖z'‖ < η →
            let A := movingNativeChart (P.O i y)
            ‖physicalT2ReferenceScalar A J q z' - physicalT2ReferenceScalar A J q z‖ ≤
              C * e^2 * ∑ k : Fin (J + 1), memory (3 / 4) J k.val * ‖z' k - z k‖ := by
  obtain ⟨S, e₀, η, K, Cq, Cz, hS, he₀, hη, hK, hCq, hCz, hMarks⟩ :=
    physicalItem4_referenceMarks_on_member support hsupport
  refine ⟨S, e₀, η, Cz, hS, he₀, hη, hCz, ?_⟩
  intro W s b P hs i y e he he' J q z z' hq hz hz' A
  let f (u : (Fin (J + 1) → ℂ) × (Fin (J + 1) → ℂ)) := physicalT2ReferenceScalar A J u.1 u.2
  obtain ⟨hAna, hBound⟩ := hMarks W s b P hs i y e he he' J
  have hq' := mem_ball_zero_iff.mpr hq
  have h := item4Physical_referenceRatio_difference_of_coordinate_bounds f q z z'
    (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz') (fun k => Cz * e ^ 2 * memory (3 / 4) J k.val)
    (fun w hw => (hAna (q, w) ⟨hq', hw⟩).differentiableAt)
    (fun w hw k => ((hBound (q, w) ⟨hq', hw⟩).2.2 k).2.trans
      (mul_le_mul_of_nonneg_left (physicalItem4_referenceDecay_le J k.val) (by positivity)))
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end TiltedIsing.Impl.RG.Packet3
