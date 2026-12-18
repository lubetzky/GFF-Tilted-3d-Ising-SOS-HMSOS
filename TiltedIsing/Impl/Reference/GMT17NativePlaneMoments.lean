-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneImageTail
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # The first spatial moment of the shell's winding error

The finite localization (6.17) reads the first moment of its rooted
quadratic coefficients. At line level, summing the image error with
this weight over the entire centered displacement cell still gives a
bound tending to zero. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem relativePositions_norm_le (n : ℕ) {x : Position} (hx : x ∈ relativePositions n) :
    ‖realPosition x‖ ≤ (side n : ℝ) / 2 := by
  change x ∈ (Finset.Icc (-(n + 2 : ℤ)) (n + 2)).product
    (Finset.Icc (-(n + 2 : ℤ)) (n + 2)) at hx
  have ⟨h₁, h₂⟩ := Finset.mem_product.mp hx
  have ⟨h₁₀, h₁₁⟩ := Finset.mem_Icc.mp h₁
  have ⟨h₂₀, h₂₁⟩ := Finset.mem_Icc.mp h₂
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have he : (side n : ℝ) / 2 = n + 2 := by unfold side; push_cast; ring
  rw [he]
  dsimp only [realPosition]
  exact ⟨abs_le.mpr ⟨by exact_mod_cast h₁₀, by exact_mod_cast h₁₁⟩,
    abs_le.mpr ⟨by exact_mod_cast h₂₀, by exact_mod_cast h₂₁⟩⟩

private theorem relativePositions_card_le (n : ℕ) :
    ((relativePositions n).card : ℝ) ≤ 4 * (1 + (side n : ℝ) / 2) ^ 2 := by
  have hcard : (relativePositions n).card = (2 * (n + 2) + 1) ^ 2 := by
    dsimp only [relativePositions]
    rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc]
    have he : ((n : ℤ) + 2 + 1 - -((n : ℤ) + 2)).toNat = 2 * (n + 2) + 1 := by omega
    rw [he, pow_two]
  rw [hcard]
  push_cast
  have h : (0 : ℝ) ≤ 2 * (n + 2) + 1 := by positivity
  have he : (side n : ℝ) / 2 = n + 2 := by unfold side; push_cast; ring
  rw [he]
  calc
    _ ≤ (2 * (1 + ((n : ℝ) + 2))) ^ 2 := pow_le_pow_left₀ h (by linarith) _
    _ = _ := by ring

/-- The line wrapping error summed with the first localization moment,
uniform for prescribed incoming ratios on a closed subdisc. -/
theorem firstMoment_finiteCovariance_sub_plane_le (j : ℕ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ r → ∀ γ γ' : Fin 4,
      (∑ x ∈ relativePositions n, (1 + ‖realPosition x‖) *
        ‖finiteCovariance n j z (0, γ) (-x, γ') -
          planeCovariance j z (0, γ) (-x, γ')‖) ≤
        C / (1 + (side n : ℝ) / 2) := by
  obtain ⟨C, hC, hwrap⟩ := norm_finiteCovariance_sub_plane_le j 4 hr₀ hr₁
  refine ⟨4 * C, by positivity, ?_⟩
  intro n z hz γ γ'
  let S := 1 + (side n : ℝ) / 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hterm (x : Position) (hx : x ∈ relativePositions n) :
      (1 + ‖realPosition x‖) *
        ‖finiteCovariance n j z (0, γ) (-x, γ') -
          planeCovariance j z (0, γ) (-x, γ')‖ ≤ C / S ^ 3 := by
    have hnorm := relativePositions_norm_le n hx
    have h := hwrap n z hz (0, γ) (-x, γ') (by simpa using hnorm)
    have hw : 1 + ‖realPosition x‖ ≤ S := by dsimp [S]; linarith
    calc
      _ ≤ S * (C / S ^ 4) :=
        mul_le_mul hw h (norm_nonneg _) hS.le
      _ = _ := by field_simp [hS.ne']
  calc
    _ ≤ ∑ _x ∈ relativePositions n, C / S ^ 3 := Finset.sum_le_sum hterm
    _ = ((relativePositions n).card : ℝ) * (C / S ^ 3) := by simp
    _ ≤ (4 * S ^ 2) * (C / S ^ 3) :=
      mul_le_mul_of_nonneg_right (relativePositions_card_le n) (by positivity)
    _ = _ := by change _ = 4 * C / S; field_simp [hS.ne']

end TiltedIsing.Impl.Reference.GMT17Native
