-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalGradBound
import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import Mathlib.Tactic

/-! # Uniform row and column masses for square-torus Taylor anchors

An anchored stretched exponential, multiplied by the rescaled area of
one sampling cell, has bounded mass. The estimate is symmetric in the
sampled point and the anchor when both lie on the grid.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- A positive envelope for replacement coefficients after moving the
decay center from the Taylor segment to its grid anchor. -/
noncomputable def taylorAnchorKernel (a ℓ : ℝ) (N : ℕ) (x : ℝ × ℝ)
    (j : Fin N × Fin N) : ℝ :=
  (ℓ / N)^2 * Real.exp (-a * Real.sqrt (quotientRadius ℓ (samplePoint ℓ N j - x)))

private theorem exp_neg_sqrt_quotientRadius_le_imageRow {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ y : ℝ × ℝ,
      Real.exp (-a * Real.sqrt (quotientRadius ℓ y)) ≤
        K * (imageRow ℓ y.1 * imageRow ℓ y.2) := by
  obtain ⟨K, hK, hp⟩ := shortMemory_polynomial_le_stretched_exp (a / 2) (by positivity)
  refine ⟨K^2, by positivity, fun {ℓ} hℓ y => ?_⟩
  let r := quotientRadius ℓ y
  let A := (1 + circDist ℓ y.1)^2
  let B := (1 + circDist ℓ y.2)^2
  have hr : 0 ≤ r := (circDist_nonneg _ _).trans (le_max_left ..)
  have hA : 0 < A := by dsimp [A]; positivity [circDist_nonneg ℓ y.1]
  have hB : 0 < B := by dsimp [B]; positivity [circDist_nonneg ℓ y.2]
  have hAr : A ≤ (1 + r)^2 :=
    pow_le_pow_left₀ (by positivity [circDist_nonneg ℓ y.1])
      (add_le_add le_rfl (le_max_left ..)) _
  have hBr : B ≤ (1 + r)^2 :=
    pow_le_pow_left₀ (by positivity [circDist_nonneg ℓ y.2])
      (add_le_add le_rfl (le_max_right ..)) _
  have hAB : A * B ≤ K^2 * Real.exp (a * Real.sqrt r) := by
    calc
      _ ≤ (K * Real.exp (a / 2 * Real.sqrt r)) *
          (K * Real.exp (a / 2 * Real.sqrt r)) :=
        mul_le_mul (hAr.trans (hp r hr)) (hBr.trans (hp r hr)) hB.le (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, sq]
        congr 2
        ring
  calc
    _ ≤ K^2 * (A⁻¹ * B⁻¹) := by
      rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hA hB)]
      calc
        _ ≤ Real.exp (-a * Real.sqrt r) * (K^2 * Real.exp (a * Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left hAB (Real.exp_nonneg _)
        _ = K^2 := by rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel,
          Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (latticeWeight_circDist_le_imageRow hℓ y.1)
        (latticeWeight_circDist_le_imageRow hℓ y.2) (by positivity) (imageRow_nonneg _ _))
      (sq_nonneg K)

/-- The anchored stretched exponential has integrable mass on every
sampling grid of bounded rescaled mesh. -/
theorem sum_taylorAnchorKernel_le {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {N : ℕ}, 0 < N → ℓ / N ≤ H →
      ∀ x, ∑ j, taylorAnchorKernel a ℓ N x j ≤ C := by
  obtain ⟨K, hK, h⟩ := exp_neg_sqrt_quotientRadius_le_imageRow ha
  refine ⟨K * (2 * (1 + H))^2, by positivity, fun {ℓ} hℓ {N} hN hm x => ?_⟩
  let R (i : Fin N) (v : ℝ) := imageRow ℓ ((ℓ / N) * ((i : ℕ) : ℝ) - v)
  have hmass (v : ℝ) : ℓ / N * ∑ i, R i v ≤ 2 * (1 + H) :=
    (sum_imageRow_le hℓ hN v).trans (by linarith)
  have hnonneg (v : ℝ) : 0 ≤ ℓ / N * ∑ i, R i v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _)
  calc
    _ ≤ ∑ j : Fin N × Fin N, (ℓ / N)^2 * (K * (R j.1 x.1 * R j.2 x.2)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (h hℓ (samplePoint ℓ N j - x)) (by positivity)
    _ = K * ((ℓ / N * ∑ i, R i x.1) * (ℓ / N * ∑ i, R i x.2)) := by
      have hprod : ∑ j : Fin N × Fin N, R j.1 x.1 * R j.2 x.2 =
          (∑ i, R i x.1) * ∑ i, R i x.2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hprod]
      ring
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hmass _) (hmass _) (hnonneg _) (by positivity)) hK.le

/-- The same constant controls each column when both arguments are grid
points. Either orientation has the same shortest torus distance. -/
theorem sum_taylorAnchorKernel_column_le {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {N : ℕ}, 0 < N → ℓ / N ≤ H →
      ∀ j, ∑ i, taylorAnchorKernel a ℓ N (samplePoint ℓ N i) j ≤ C := by
  obtain ⟨C, hC, h⟩ := sum_taylorAnchorKernel_le ha hH
  refine ⟨C, hC, fun {ℓ} hℓ {N} hN hm j => ?_⟩
  refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans
    (h hℓ hN hm (samplePoint ℓ N j))
  unfold taylorAnchorKernel
  rw [← neg_sub (samplePoint ℓ N i) (samplePoint ℓ N j)]
  simp only [quotientRadius, Prod.fst_neg, Prod.snd_neg, circDist_neg]

end TiltedIsing.Impl.Reference.GMT20Parameters
