-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Continuity of bounded reference readouts from their complex line restrictions -/

public section

namespace TiltedIsing.Impl.RG

open Metric Set Complex

/-- A bounded function on a ball whose complex affine line restrictions are analytic is
continuous there. The derivative bound on each segment comes from a circle contained
in the ball, with radius inversely proportional to the segment length. -/
theorem coefficientRg_continuousOn_ball_of_analytic_lines
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {R M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ y ∈ ball c R, ‖f y‖ ≤ M)
    (ha : ∀ x v : E, ∀ t : ℂ, x + t • v ∈ ball c R →
      AnalyticAt ℂ (fun u : ℂ => f (x + u • v)) t) :
    ContinuousOn f (ball c R) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  let d := (R - dist x c) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (mem_ball.mp hx))
  have hbound (y : E) (hy : dist y x < d) :
      dist (f y) (f x) ≤ (M / d) * dist y x := by
    by_cases he : y = x
    · simp [he]
    let v := y - x
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let r := d / ‖v‖
    have hr : 0 < r := div_pos hd hv
    let g (u : ℂ) := f (x + u • v)
    let U : Set ℂ := (fun u : ℂ => x + u • v) ⁻¹' ball c R
    have hU : IsOpen U := isOpen_ball.preimage (by fun_prop)
    have hg : DifferentiableOn ℂ g U := fun u hu =>
      (ha x v u hu).differentiableAt.differentiableWithinAt
    have hsub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : closedBall (t : ℂ) r ⊆ U := by
      intro u hu
      have hu' := norm_add_le (u - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, ← dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg ht.1] at hu'
      have hnorm : ‖u‖ ≤ r + 1 := hu'.trans (add_le_add (mem_closedBall.mp hu) ht.2)
      change x + u • v ∈ ball c R
      apply mem_ball.mpr
      have htriangle := dist_triangle (x + u • v) x c
      rw [dist_eq_norm (x + u • v) x, add_sub_cancel_left, norm_smul] at htriangle
      have hmul := mul_le_mul_of_nonneg_right hnorm hv.le
      have hrd : r * ‖v‖ = d := div_mul_cancel₀ d hv.ne'
      rw [add_mul, one_mul, hrd] at hmul
      rw [dist_eq_norm] at hy
      change ‖v‖ < d at hy
      dsimp only [d] at *
      linarith
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv g (t : ℂ)‖ ≤ (M / d) * ‖v‖ := by
      rw [← Complex.cderiv_eq_deriv hU hg hr (hsub t ht)]
      exact (Complex.norm_cderiv_le hr (fun u hu => hb _ (hsub t ht (sphere_subset_closedBall hu)))).trans_eq
        (by dsimp only [r]; field_simp)
    have hreal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun s : ℝ => g s) (deriv g (t : ℂ)) (Icc 0 1) t := by
      have htU := hsub t ht (mem_closedBall_self hr.le)
      exact ((hg.differentiableAt (hU.mem_nhds htU)).hasDerivAt.comp_ofReal).hasDerivWithinAt
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hreal (fun t ht => hder t (Ico_subset_Icc_self ht))
    simpa [dist_eq_norm, g, v] using hmv
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := M / d
  have ha₀ : 0 ≤ a := div_nonneg hM hd.le
  have ha₁ : 0 < a + 1 := by linarith
  refine ⟨min d (ε / (a + 1)), lt_min hd (div_pos hε ha₁), fun y hy => ?_⟩
  have hsmall := (lt_min_iff.mp hy).2
  have hε' := (lt_div_iff₀ ha₁).mp hsmall
  have hcompare : a * dist y x ≤ dist y x * (a + 1) := by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
  exact (hbound y (lt_min_iff.mp hy).1).trans_lt (hcompare.trans_lt hε')

end TiltedIsing.Impl.RG
