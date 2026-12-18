-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Cauchy bounds for the signed receiving measures -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Scalar holomorphy on measurable sets and a common variation bound
control variations of coupling differences on an interior disc. The
Cauchy estimate is applied to a single signed test on each partition. -/
theorem receivingVariation_sub_le_of_differentiableOn
    {X : Type*} [MeasurableSpace X] (U : ℂ → VectorMeasure X ℂ)
    {d r B : ℝ} (hrd : r < d) (hB₀ : 0 ≤ B)
    (hEval : ∀ S, MeasurableSet S → DifferentiableOn ℂ (fun g => U g S) (ball 0 d))
    (hB : ∀ g ∈ ball (0 : ℂ) d, (U g).variation univ ≤ ENNReal.ofReal B)
    {g h : ℂ} (hg : g ∈ ball 0 r) (hh : h ∈ ball 0 r) :
    (U g - U h).variation univ ≤ ENNReal.ofReal (B / (d - r) * dist g h) := by
  classical
  by_contra! hlt
  obtain ⟨P, hP, hDisj, hMeas, hSum⟩ :=
    (U g - U h).exists_lt_sum_of_lt_variation MeasurableSet.univ hlt
  let phase (S : Set X) : ℂ := if (U g - U h) S = 0 then 0
    else (‖(U g - U h) S‖ : ℂ) / (U g - U h) S
  have hPhase (S : Set X) : ‖phase S‖ ≤ 1 := by
    by_cases hS : (U g - U h) S = 0
    · simp only [phase, ite_eq_left hS, norm_zero, zero_le_one]
    dsimp only [phase]
    rw [ ite_eq_right hS, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hS)]
  have hAlign (S : Set X) : phase S * (U g - U h) S = (‖(U g - U h) S‖ : ℂ) := by
    by_cases hS : (U g - U h) S = 0
    · simp only [phase, ite_eq_left hS, zero_mul, hS, norm_zero, Complex.ofReal_zero]
    dsimp only [phase]
    rw [ite_eq_right hS, div_mul_cancel₀ _ hS]
  let F (z : ℂ) : ℂ := ∑ S ∈ P, phase S * U z S
  have hF : DifferentiableOn ℂ F (ball 0 d) :=
    DifferentiableOn.fun_sum fun S hS => (hEval S (hMeas S hS)).const_mul (phase S)
  have hFn z (hz : z ∈ ball (0 : ℂ) d) : ‖F z‖ ≤ B := by
    calc
      ‖F z‖ ≤ ∑ S ∈ P, ‖U z S‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hPhase S)
      _ ≤ B := by
        apply (ENNReal.ofReal_le_ofReal_iff hB₀).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simpa only [ofReal_norm] using ((U z).le_variation MeasurableSet.univ hP hDisj).trans (hB z hz)
  have hDeriv z (hz : z ∈ ball (0 : ℂ) r) : ‖deriv F z‖ ≤ B / (d-r) := by
    have hSub : closedBall z (d-r) ⊆ ball 0 d := by
      intro w hw
      exact mem_ball.mpr ((dist_triangle w z 0).trans_lt (by linarith [mem_closedBall.mp hw, mem_ball.mp hz]))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hrd)
      (hF.diffContOnCl_ball hSub) fun w hw => hFn w (hSub (sphere_subset_closedBall hw))
  have hLip := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hF.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hrd.le hz)))
    hDeriv hh hg
  rw [show F g - F h = (∑ S ∈ P, (‖(U g - U h) S‖ : ℂ)) by
    simp only [F, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_apply, hAlign]] at hLip
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ← dist_eq_norm] at hLip
  have hBound := ENNReal.ofReal_le_ofReal hLip
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at hBound
  exact hSum.not_ge (by simpa only [ofReal_norm] using hBound)

end TiltedIsing.Impl.Reference.Packet7R1
