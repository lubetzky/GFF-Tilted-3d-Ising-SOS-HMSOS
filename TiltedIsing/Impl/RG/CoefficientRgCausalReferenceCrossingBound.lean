-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointCarry
public import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # A normalization-ratio mark on the sampled outgoing kernel -/

public section

namespace TiltedIsing.Impl.RG

open Metric

/-- Apply the outgoing ratio to the actual sampled remainder, keeping
the contraction and trimming scale fixed. The ratio mark preserves any
activity bound on the remainder in the reference normalization. The
Cauchy radius is fixed before the chart and shell (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgReferenceCrossing_analytic_bound_of_trim
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (D : InfraredShellData) (k : ℕ) (U : JetKernel p)
    (K : JetKernelTreeFiniteSpace p Q)
    (hK : K.val = (U.normalize jetNormalizationReference).trim D k) :
    let F (z : ℂ) := jetKernelDegreeOperator p Q (jetNormalizationReference / (1 + z)) K
    AnalyticOnNhd ℂ F (ball (0 : ℂ) (1 / 96)) ∧
      (∀ z : ℂ, ‖z‖ < 1 / 96 →
        (F z).val = (U.normalize (1 + z)).trim D k ∧ ‖F z‖ ≤ ‖K‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 192 → ‖deriv F z‖ ≤ 384 * ‖K‖ := by
  intro F
  have hratio (z : ℂ) (hz : ‖z‖ < 1 / 96) :
      ‖jetNormalizationReference / (1 + z)‖ < 1 :=
    jetNormalizationReference_ratio_lt (1 + z) (by simpa [add_sub_cancel_left] using hz)
  have hζ (z : ℂ) (hz : ‖z‖ < 1 / 96) : (1 : ℂ) + z ≠ 0 := by
    intro hzero
    have hnorm := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add, hzero, norm_zero] at hnorm
    linarith
  have ha : AnalyticOnNhd ℂ F (ball (0 : ℂ) (1 / 96)) := by
    intro z hz
    have hu := mem_ball_zero_iff.mp hz
    have hg : AnalyticAt ℂ (fun t : ℂ => jetNormalizationReference / (1 + t)) z :=
      analyticAt_const.div (analyticAt_const.add analyticAt_id) (hζ z hu)
    have hO := (jetKernelDegreeOperator_analyticAt p Q _ (hratio z hu)).comp
      (f := fun t : ℂ => jetNormalizationReference / (1 + t)) hg
    exact ((ContinuousLinearMap.apply ℂ (JetKernelTreeFiniteSpace p Q) K).analyticAt _).comp hO
  have hv (z : ℂ) (hz : ‖z‖ < 1 / 96) :
      (F z).val = (U.normalize (1 + z)).trim D k ∧ ‖F z‖ ≤ ‖K‖ := by
    let b (n : ℕ) := (jetNormalizationReference / (1 + z)) ^ n
    have he : (F z).val = K.val.degreeMultiply b :=
      jetKernelDegreeOperator_kernel p Q _ (hratio z hz) K
    constructor
    · rw [he, hK, ← JetKernel.trim_degreeMultiply]
      exact congrArg (fun V : JetKernel p => V.trim D k)
        (U.normalize_reference_degreeMultiply jetNormalizationReference (1 + z)
          (by norm_num [jetNormalizationReference]))
    · have hn : ∀ n, ‖b n‖ ≤ 1 := by
        intro n
        dsimp [b]
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hratio z hz).le
      have hm := K.val.degreeMultiply_normAt_le b 1 zero_le_one hn Q.κ Q.ρ Q.s Q.scale_pos.le
      rw [ENNReal.ofReal_one, one_mul, ← he] at hm
      exact ENNReal.toReal_mono K.property.2.ne hm
  refine ⟨ha, hv, ?_⟩
  intro z hz
  let r : ℝ := 1 / 384
  have hr : 0 < r := by norm_num [r]
  have hsmall : closedBall z r ⊆ ball (0 : ℂ) (1 / 96) := by
    intro t ht
    have hdist : ‖t - z‖ ≤ 1 / 384 := by simpa only [mem_closedBall, dist_eq_norm, r] using ht
    apply mem_ball_zero_iff.mpr
    calc
      ‖t‖ = ‖t - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 / 96 := by linarith only [hdist, hz]
  have hdiff := ha.differentiableOn.mono (closure_ball_subset_closedBall.trans hsmall)
  have hnorm := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff.diffContOnCl
    (fun t ht => (hv t (mem_ball_zero_iff.mp (hsmall (sphere_subset_closedBall ht)))).2)
  exact hnorm.trans_eq (by dsimp [r]; ring)

end TiltedIsing.Impl.RG
