-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSeries
public import Mathlib.Analysis.Complex.MeanValue

import Mathlib.Tactic

/-! # A common derivative envelope from a complex disc mass bound -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Real

/-- Cauchy's formula controls the half-disc supremum of one term by
twice its mean boundary norm, so the dominating function can be
summed over fixed addresses using only finite-sum mass bounds. -/
theorem norm_le_two_mul_circleAverage_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (R : ℝ) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball 0 R)) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    ‖f w‖ ≤ 2 * circleAverage (fun z => ‖f z‖) 0 R := by
  have hw' : w ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hmean := DiffContOnCl.circleAverage_smul_div (R := R) (c := (0 : ℂ)) (w := w)
    (by simpa only [abs_of_pos hR] using hf) (by simpa only [abs_of_pos hR] using hw')
  rw [← hmean]
  apply norm_circleAverage_le_circleAverage_norm.trans
  let k (z : ℂ) := (z - 0) / (z - w)
  have hs (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖z‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using hz
  have hk₀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : z - w ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, hs z hz] at hw
    linarith
  have hk : ContinuousOn k (sphere 0 R) :=
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hk₀
  have hc : ContinuousOn f (sphere 0 R) := by
    have hclosure : closure (ball (0 : ℂ) R) = closedBall 0 R := closure_ball _ hR.ne'
    exact hf.continuousOn.mono (hclosure.symm ▸ sphere_subset_closedBall)
  rw [show 2 * circleAverage (fun z => ‖f z‖) 0 R =
      circleAverage (fun z => 2 * ‖f z‖) 0 R from
    (circleAverage_fun_smul (a := (2 : ℝ)) (f := fun z => ‖f z‖)).symm]
  apply circleAverage_mono
  · exact (hk.smul hc).norm.circleIntegrable hR.le
  · exact (continuous_const.continuousOn.mul hc.norm).circleIntegrable hR.le
  intro z hz
  rw [abs_of_pos hR] at hz
  change ‖k z • f z‖ ≤ 2 * ‖f z‖
  rw [norm_smul]
  change ‖(z - 0) / (z - w)‖ * ‖f z‖ ≤ _
  rw [sub_zero, norm_div, hs z hz]
  have hsub : R / 2 ≤ ‖z - w‖ := by
    have hi := norm_sub_norm_le z w
    rw [hs z hz] at hi
    linarith
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (lt_of_lt_of_le (by positivity) hsub)).2 (by linarith)) (norm_nonneg _)

/-- A uniform bound on finite sums of boundary norms yields a single
summable envelope for both values and derivatives on the quarter disc. -/
theorem discEnvelope_of_finset_mass
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (R M : ℝ) (hR : 0 < R)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 R))
    (hM : ∀ (s : Finset I) z, z ∈ sphere (0 : ℂ) R → ∑ i ∈ s, ‖F i z‖ ≤ M) :
    ∃ b : I → ℝ, Summable b ∧ (∑' i, b i) ≤ 2 * M ∧
      (∀ i z, z ∈ closedBall (0 : ℂ) (R / 2) → ‖F i z‖ ≤ b i) ∧
      ∀ i z, z ∈ closedBall (0 : ℂ) (R / 4) → ‖deriv (F i) z‖ ≤ (4 / R) * b i := by
  let b i := 2 * circleAverage (fun z => ‖F i z‖) 0 R
  have hnon i : 0 ≤ b i := mul_nonneg (by norm_num)
    (circleAverage_nonneg_of_nonneg (fun _ _ => norm_nonneg _))
  have hcont (i : I) : ContinuousOn (fun z => ‖F i z‖) (sphere 0 R) := by
    have hc := (hF i).continuousOn
    rw [closure_ball _ hR.ne'] at hc
    exact hc.norm.mono sphere_subset_closedBall
  have hfinite (s : Finset I) : ∑ i ∈ s, b i ≤ 2 * M := by
    rw [show (∑ i ∈ s, b i) = 2 * ∑ i ∈ s, circleAverage (fun z => ‖F i z‖) 0 R by
      simp only [b, Finset.mul_sum]]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← circleAverage_fun_sum (fun i _ => (hcont i).circleIntegrable hR.le)]
    apply circleAverage_mono_on_of_le_circle
    · exact (continuousOn_finsetSum _ (fun i _ => hcont i)).circleIntegrable hR.le
    · intro z hz
      exact hM s z (by simpa only [abs_of_pos hR] using hz)
  have hv (i : I) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 2)) : ‖F i z‖ ≤ b i :=
    norm_le_two_mul_circleAverage_norm (F i) R hR (hF i)
      (by simpa only [mem_closedBall, dist_zero_right] using hz)
  refine ⟨b, summable_of_sum_le hnon hfinite, Real.tsum_le_of_sum_le hnon hfinite, hv, ?_⟩
  intro i z hz
  have hzin : ‖z‖ ≤ R / 4 := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hclosed : closedBall z (R / 4) ⊆ closedBall (0 : ℂ) (R / 2) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    have hw' := mem_closedBall.mp hw
    have htri := dist_triangle w z (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  have hinner : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := by
    intro w hw
    have hw' := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith)
  have hopen : ball z (R / 4) ⊆ ball 0 R :=
    ball_subset_closedBall.trans (hclosed.trans hinner)
  have hd : DiffContOnCl ℂ (F i) (ball z (R / 4)) := by
    refine ⟨(hF i).differentiableOn.mono hopen, ?_⟩
    rw [closure_ball _ (by positivity : R / 4 ≠ 0)]
    exact (hF i).differentiableOn.continuousOn.mono (hclosed.trans hinner)
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
    hd (fun w hw => hv i w (hclosed (sphere_subset_closedBall hw)))
  exact he.trans_eq (by ring)

/-- Absolute ordinary masses of holomorphic address values on one circle
justify differentiation of the whole signed sum on the smaller disc.
The envelope is derived from the circle mass and is independent of the
exhaustion and the point of differentiation. -/
theorem hasDerivAt_tsum_of_finset_disc_mass
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (R M : ℝ) (hR : 0 < R)
    (hF : ∀ i, DiffContOnCl ℂ (F i) (ball 0 R))
    (hM : ∀ (s : Finset I) z, z ∈ sphere (0 : ℂ) R → ∑ i ∈ s, ‖F i z‖ ≤ M)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R / 4)) :
    HasDerivAt (fun w => ∑' i, F i w) (∑' i, deriv (F i) z) z ∧
      Summable (fun i => ‖deriv (F i) z‖) := by
  obtain ⟨b, hb, _, hvalues, hderiv⟩ := discEnvelope_of_finset_mass F R M hR hF hM
  have hsub : ball (0 : ℂ) (R / 2) ⊆ ball (0 : ℂ) R := by
    intro w hw
    exact mem_ball.mpr ((mem_ball.mp hw).trans (by linarith))
  have hz' : z ∈ ball (0 : ℂ) (R / 2) :=
    mem_ball.mpr ((mem_ball.mp hz).trans (by linarith))
  have hd (i : I) : DifferentiableOn ℂ (F i) (ball (0 : ℂ) (R / 2)) :=
    (hF i).differentiableOn.mono hsub
  have hbound i w (hw : w ∈ ball (0 : ℂ) (R / 2)) : ‖F i w‖ ≤ b i :=
    hvalues i w (ball_subset_closedBall hw)
  have hsum := Complex.hasSum_deriv_of_summable_norm hb hd isOpen_ball hbound hz'
  have hfun := Complex.differentiableOn_tsum_of_summable_norm hb hd isOpen_ball hbound
  have hbase := (hfun.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt
  exact ⟨hsum.tsum_eq.symm ▸ hbase,
    (hb.mul_left (4 / R)).of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => hderiv i z (ball_subset_closedBall hz))⟩

end TiltedIsing.Impl.RG.Packet3
