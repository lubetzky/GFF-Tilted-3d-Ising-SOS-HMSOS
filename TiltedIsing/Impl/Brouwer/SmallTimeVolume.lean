-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Brouwer.SmallTimeMap
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The small-time volume identity

The second half of the project's proof of Brouwer's fixed-point theorem, which follows
the volume argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by
C. A. Rogers (Amer. Math. Monthly 87 (1980), 525--527).

For `‖A‖ < 1` the determinant of `1 + A` is positive (it is continuous along the segment
`s ↦ 1 + s • A`, never zero there and equal to `1` at `s = 0`).  Combining this with the change of
variables formula `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image` and
`TiltedIsing.Impl.Brouwer.image_add_smul_eq`, the integral over the closed unit ball of
`det (1 + t • G' x)` equals the volume of the ball for all small `t ≥ 0`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For `0 ≤ s ≤ 1` and `‖A‖ < 1` the endomorphism `1 + s • A` has nonzero determinant. -/
theorem det_one_add_smul_ne_zero {A : V →L[ℝ] V} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : ‖A‖ < 1) : ((1 : V →L[ℝ] V) + s • A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h)
  have hv' : v + s • A v = 0 := by simpa using hv
  have h1 : ‖v‖ = s * ‖A v‖ := by
    calc ‖v‖ = ‖-(s • A v)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hv')
      _ = s * ‖A v‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hs0]
  have h2 : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  nlinarith [norm_nonneg A, norm_nonneg (A v), mul_nonneg (norm_nonneg A) h3.le]

/-- For `‖A‖ < 1` the determinant of `1 + A` is positive. -/
theorem det_one_add_pos {A : V →L[ℝ] V} (hA : ‖A‖ < 1) :
    0 < ((1 : V →L[ℝ] V) + A).det := by
  have hc : Continuous fun s : ℝ => ((1 : V →L[ℝ] V) + s • A).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  by_contra hneg
  have h1 : ((1 : V →L[ℝ] V) + (1 : ℝ) • A).det ≤ 0 := by simpa using not_lt.1 hneg
  have h0 : ((1 : V →L[ℝ] V) + (0 : ℝ) • A).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h1, by rw [h0]; exact zero_le_one⟩)
  exact det_one_add_smul_ne_zero hs0 hs1 hA hs

variable [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {G : V → V} {G' : V → V →L[ℝ] V} {C : ℝ}

/-- The volume identity for a fixed small time `t`: if `x ↦ x + t • G x` maps the closed unit ball
into itself and `t * C < 1`, then the integral over the ball of `det (1 + t • G' x)` is the volume
of the ball. -/
theorem integral_det_one_add_smul_eq_measure
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hG'c : ContinuousOn G' (closedBall (0 : V) 1))
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1)
    (hmaps : ∀ x ∈ closedBall (0 : V) 1, ‖x + t • G x‖ ≤ 1) :
    ∫ x in closedBall (0 : V) 1, ((1 : V →L[ℝ] V) + t • G' x).det ∂μ =
      (μ (closedBall (0 : V) 1)).toReal := by
  have hf' : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt (fun y => y + t • G y)
      ((1 : V →L[ℝ] V) + t • G' x) (closedBall (0 : V) 1) x := fun x hx =>
    (hasFDerivWithinAt_id x _).add ((hG x hx).const_smul t)
  have key := lintegral_abs_det_fderiv_eq_addHaar_image μ measurableSet_closedBall hf'
    (injOn_add_smul hG hC ht0 htC)
  rw [image_add_smul_eq hG hC hG0 ht0 htC hmaps] at key
  have hpos : ∀ x ∈ closedBall (0 : V) 1, 0 < ((1 : V →L[ℝ] V) + t • G' x).det := fun x hx =>
    det_one_add_pos (by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC)
  have hcont : ContinuousOn (fun x => ((1 : V →L[ℝ] V) + t • G' x).det)
      (closedBall (0 : V) 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (hG'c.const_smul t))
  rw [integral_eq_lintegral_of_nonneg_ae, ← key]
  · congr 1
    refine setLIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    rw [abs_of_pos (hpos x hx)]
  · exact (ae_restrict_iff' measurableSet_closedBall).2
      (Filter.Eventually.of_forall fun x hx => (hpos x hx).le)
  · exact hcont.aestronglyMeasurable measurableSet_closedBall

/-- **Small-time volume identity** (Milnor, Rogers).  Let `G` be differentiable within the closed
unit ball `B` with continuous derivative `G'` on `B`, vanishing on the unit sphere, and such that
`x + t • G x ∈ B` for `x ∈ B` and `t ∈ [0, 1]`.  Then for all sufficiently small `t ≥ 0` the
integral over `B` of `det (1 + t • G' x)` equals the volume of `B`. -/
theorem exists_pos_forall_integral_det_one_add_smul_eq
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hG'c : ContinuousOn G' (closedBall (0 : V) 1)) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    (hmaps : ∀ x ∈ closedBall (0 : V) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖x + t • G x‖ ≤ 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ico 0 t₀,
      ∫ x in closedBall (0 : V) 1, ((1 : V →L[ℝ] V) + t • G' x).det ∂μ =
        (μ (closedBall (0 : V) 1)).toReal := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hG'c
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  refine ⟨min 1 (C + 1)⁻¹, lt_min one_pos (inv_pos.2 (by linarith)), fun t ⟨ht0, ht⟩ => ?_⟩
  have ht1 : t < 1 := ht.trans_le (min_le_left _ _)
  have ht2 : t < (C + 1)⁻¹ := ht.trans_le (min_le_right _ _)
  have htC : t * C < 1 := by
    have : t * (C + 1) < 1 :=
      calc t * (C + 1) < (C + 1)⁻¹ * (C + 1) := mul_lt_mul_of_pos_right ht2 (by linarith)
        _ = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith
  exact integral_det_one_add_smul_eq_measure μ hG hG'c hC hG0 ht0 htC
    fun x hx => hmaps x hx t ⟨ht0, ht1.le⟩

end TiltedIsing.Impl.Brouwer
