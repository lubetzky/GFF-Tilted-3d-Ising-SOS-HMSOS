-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Choose the correction source radius from uniform numerical caps -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Select a radius and combined child budget before choosing the
chart. Here `K` is the common coefficient of the marked geometric
source series and `lam` caps the correction shell ratio. The
corrected branching count uses the common ratio cap `3/4`. -/
theorem vacuumCorrection_commonSourceRadius_of_caps
    {σ x₀ lam K : ℝ} (hσ : 0 < σ) (hx₀ : 0 ≤ x₀) (hlam : 0 ≤ lam)
    (hK : 0 ≤ K) (hsmall : lam * x₀ ≤ 1/4) :
    ∃ R X : ℝ, 0 < R ∧ R / σ < 1 ∧ 0 < X ∧
      ∀ u M ratio : ℝ, u ≤ x₀ → M ≤ K → ratio ≤ lam →
        u + M * (R / σ) * (1 - R / σ)⁻¹ ≤ X ∧ ratio * X / 2 ≤ 3/4 := by
  let t := 1 / (2 * (1 + lam) * (1 + K))
  let R := σ * t
  let X := x₀ + (1+lam)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  have hden : 0 < (2 * (1 + lam) * (1 + K)) := by positivity
  have hhalf : t ≤ 1/2 := by
    unfold t
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have ht₁ : t < 1 := hhalf.trans_lt (by norm_num)
  have hR : R / σ = t := by dsimp only [R]; field_simp
  have hX : 0 < X := add_pos_of_nonneg_of_pos hx₀ (by positivity)
  refine ⟨R, X,mul_pos hσ ht,hR ▸ ht₁,hX,?_⟩
  intro u M ratio hu hM hRatio
  rw [hR]
  have hθ : t * (1-t)⁻¹ ≤ 2*t := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sub_pos.mpr ht₁)).2
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hhalf)]
  have hMt : K*(2*t) ≤ (1+lam)⁻¹ := by
    calc
      _ = (K/(1+K)) / (1+lam) := by
        dsimp only [t]
        field_simp
      _ ≤ (1+lam)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity))
          (by positivity)
  constructor
  · have hP : M * t * (1-t)⁻¹ ≤ (1+lam)⁻¹ := by
      rw [mul_assoc]
      exact (mul_le_mul hM hθ (by positivity [sub_pos.mpr ht₁]) hK).trans hMt
    exact add_le_add hu hP
  · have h1 : lam * (1+lam)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : ratio * X ≤ lam * X := mul_le_mul_of_nonneg_right hRatio hX.le
    dsimp only [X] at *
    rw [mul_add] at h2
    linarith

end TiltedIsing.Impl.RG.Packet3

