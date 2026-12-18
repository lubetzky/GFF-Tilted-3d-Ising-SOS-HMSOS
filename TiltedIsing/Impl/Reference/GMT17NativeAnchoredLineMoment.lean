-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneMoments
import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import Mathlib.Tactic

/-! # Anchored line bounds for the connected expansion

At a fixed scale, one summable spatial majorant controls the first
moment of the actual plane covariance over the whole ratio disc.
The finite winding error supplies a period-uniform first moment for
the finite covariance as well.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG

/-- A common spatial majorant for the fixed-scale plane line and its
first displacement moment, uniform in the incoming ratio and labels. -/
theorem planeCovariance_firstMoment_majorant (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (a b : Fin 4) (x : Position),
        (1 + ‖realPosition x‖) * ‖planeCovariance j z (0, a) (-x, b)‖ ≤ M x := by
  classical
  choose C hC hdec using fun a : Fin 4 =>
    covarianceLift_interpolation_decay_uniform j a 5 hρ₀ hρ₁
  let D := ∑ a : Fin 4, C a
  let w (k : ℤ) := latticeWeight (k : ℝ)
  let W (x : Position) := w x.1 * w x.2
  have hw : Summable w := by
    simpa [w] using summable_latticeWeight_sub 0 (h := 1) zero_lt_one
  have hW : Summable W := hw.mul_of_nonneg hw (fun _ => latticeWeight_nonneg _)
    (fun _ => latticeWeight_nonneg _)
  have hW₀ (x : Position) : 0 ≤ W x :=
    mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => hC a
  refine ⟨fun x => D * W x, hW.mul_left D, fun x => mul_nonneg hD (hW₀ x), ?_⟩
  intro z hz a b x
  by_cases hab : a = b
  · have h := hdec a z hz (-realPosition x)
    rw [planeCovariance_eq_interpolation j z (0, a) (-x, b) hab]
    simp only [zero_sub, neg_neg, norm_neg] at h ⊢
    have hWq : W x = ((1 + |(x.1 : ℝ)|) ^ 2 * (1 + |(x.2 : ℝ)|) ^ 2)⁻¹ := by
      simp [W, w, latticeWeight, mul_comm]
    rw [hWq, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    have h₁ : |(x.1 : ℝ)| ≤ ‖realPosition x‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
    have h₂ : |(x.2 : ℝ)| ≤ ‖realPosition x‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
    have hp : (1 + |(x.1 : ℝ)|) ^ 2 * (1 + |(x.2 : ℝ)|) ^ 2 ≤ (1 + ‖realPosition x‖) ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      gcongr
    calc
      _ ≤ (1 + ‖realPosition x‖) *
          ‖shellInverseFourierInterpolation (covarianceLift j z a) (-realPosition x)‖ *
          (1 + ‖realPosition x‖) ^ 4 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
      _ ≤ D := h.trans (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a))
  · simp only [planeCovariance, ite_eq_right hab, norm_zero, mul_zero]
    exact mul_nonneg hD (hW₀ x)

/-- The first moment of the finite line over the centered displacement cell
is bounded independently of the period, for all ratios on the compact disc. -/
theorem finiteCovariance_firstMoment_bound (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ → ∀ a b : Fin 4,
      (∑ x ∈ relativePositions n, (1 + ‖realPosition x‖) *
        ‖finiteCovariance n j z (0, a) (-x, b)‖) ≤ B := by
  obtain ⟨M, hM, hM₀, hMbound⟩ := planeCovariance_firstMoment_majorant j hρ₀ hρ₁
  obtain ⟨C, hC, hwrap⟩ := firstMoment_finiteCovariance_sub_plane_le j hρ₀ hρ₁
  refine ⟨(∑' x, M x) + C, add_nonneg (tsum_nonneg hM₀) hC, ?_⟩
  intro n z hz a b
  let P (x : Position) := (1 + ‖realPosition x‖) * ‖planeCovariance j z (0, a) (-x, b)‖
  let E (x : Position) := (1 + ‖realPosition x‖) * ‖finiteCovariance n j z (0, a) (-x, b) -
    planeCovariance j z (0, a) (-x, b)‖
  calc
    _ ≤ ∑ x ∈ relativePositions n, (P x + E x) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only [P, E]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let P := planeCovariance j z (0, a) (-x, b)
      let F := finiteCovariance n j z (0, a) (-x, b)
      change ‖F‖ ≤ ‖P‖ + ‖F - P‖
      calc
        ‖F‖ = ‖P + (F - P)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add
      · exact (Finset.sum_le_sum fun x _ => hMbound z hz a b x).trans
          (hM.sum_le_tsum _ (fun x _ => hM₀ x))
      · exact (hwrap n z hz a b).trans (div_le_self hC (le_add_of_nonneg_right (by positivity)))

end TiltedIsing.Impl.Reference.GMT17Native
