-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaExpand

/-! # KSW Lemma 6.5, part 4: lower bounds for `|1 − ξ b|` and logarithm comparison

Replacement argument: if `‖b‖ ≤ e^{−κt}` and
`‖1 − b‖ ≤ C₁ t` then `‖1 − ξ b‖ ≥ c₀ ρ` whenever `ρ ≤ ‖ξ − 1‖ + 2π t`, `ρ ≤ 3`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

theorem ksw_one_sub_exp_ge {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - Real.exp (-κ)) * t ≤ 1 - Real.exp (-(κ * t)) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-κ)) (sub_nonneg.2 ht1) ht0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have : t * -κ = -(κ * t) := by ring
  rw [this] at h
  nlinarith

theorem ksw_lower_one_sub {κ C₁ : ℝ} (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ξ b : ℂ) (t ρ : ℝ), ‖ξ‖ = 1 → 0 ≤ t → ‖b‖ ≤ Real.exp (-(κ * t)) →
      ‖1 - b‖ ≤ C₁ * t → ρ ≤ 3 → ρ ≤ ‖ξ - 1‖ + 2 * Real.pi * t → c₀ * ρ ≤ ‖1 - ξ * b‖ := by
  set c₂ : ℝ := 1 - Real.exp (-κ) with hc₂
  have hc₂0 : 0 < c₂ := by
    have : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hc₂1 : c₂ ≤ 1 := by have := Real.exp_pos (-κ); linarith
  have hπ := Real.pi_pos
  set D : ℝ := 1 + (C₁ + 2 * Real.pi) / c₂ with hD
  have hD1 : 1 ≤ D := by have : 0 ≤ (C₁ + 2 * Real.pi) / c₂ := by positivity
                         linarith
  refine ⟨min (c₂ / 3) (1 / D), lt_min (by positivity) (by positivity), ?_⟩
  intro ξ b t ρ hξ ht hb hb1 hρ3 hρ
  have hX1 : 1 - ‖b‖ ≤ ‖1 - ξ * b‖ := by
    calc 1 - ‖b‖ = ‖ξ‖ - ‖ξ * b‖ * 0 - ‖b‖ := by rw [hξ]; ring
      _ ≤ ‖1 - ξ * b‖ := by
        have := norm_sub_norm_le (1 : ℂ) (ξ * b)
        rw [norm_mul, hξ, one_mul] at this
        simp at this; linarith [norm_nonneg ξ]
  by_cases ht1 : 1 ≤ t
  · have : c₂ ≤ 1 - ‖b‖ := by
      have : ‖b‖ ≤ Real.exp (-κ) := hb.trans (Real.exp_le_exp.2 (by nlinarith))
      linarith
    have h3 : min (c₂ / 3) (1 / D) ≤ c₂ / 3 := min_le_left _ _
    by_cases hρ0 : ρ ≤ 0
    · have : 0 ≤ ‖1 - ξ * b‖ := norm_nonneg _
      nlinarith [lt_min (by positivity : 0 < c₂ / 3) (by positivity : 0 < 1 / D)]
    · push_neg at hρ0
      nlinarith
  · push_neg at ht1
    have hcb : c₂ * t ≤ 1 - ‖b‖ := by
      have := ksw_one_sub_exp_ge hκ ht ht1.le
      linarith
    have hA : ‖1 - ξ * b‖ ≥ ‖1 - ξ‖ - C₁ * t := by
      have h1 : 1 - ξ * b = (1 - ξ) + ξ * (1 - b) := by ring
      rw [h1]
      have := norm_sub_norm_le (1 - ξ) (-(ξ * (1 - b)))
      have h2 := norm_add_le (1 - ξ) (ξ * (1 - b))
      have h3 : ‖ξ * (1 - b)‖ ≤ C₁ * t := by rw [norm_mul, hξ, one_mul]; exact hb1
      have h4 := norm_sub_le_norm_add (1 - ξ) (ξ * (1 - b)) 
      linarith
    have hnorm : ‖1 - ξ‖ = ‖ξ - 1‖ := norm_sub_rev _ _
    set X := ‖1 - ξ * b‖
    have hXt : c₂ * t ≤ X := hcb.trans hX1
    have : ρ ≤ D * X := by
      have h5 : ρ ≤ X + C₁ * t + 2 * Real.pi * t := by linarith
      have h6 : (C₁ + 2 * Real.pi) * t ≤ (C₁ + 2 * Real.pi) / c₂ * X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂0]
        nlinarith [mul_nonneg (by positivity : 0 ≤ C₁ + 2 * Real.pi) (sub_nonneg.2 hXt)]
      rw [hD]; nlinarith
    have hmin : min (c₂ / 3) (1 / D) ≤ 1 / D := min_le_right _ _
    by_cases hρ0 : ρ ≤ 0
    · nlinarith [norm_nonneg (1 - ξ * b), lt_min (by positivity : 0 < c₂ / 3) (by positivity : 0 < 1 / D)]
    · push_neg at hρ0
      have hX0 : 0 ≤ X := norm_nonneg _
      calc min (c₂ / 3) (1 / D) * ρ ≤ 1 / D * ρ := by gcongr
        _ ≤ 1 / D * (D * X) := by gcongr
        _ = X := by field_simp

theorem ksw_log_norm_sub_le {x y : ℂ} {m : ℝ} (hm : 0 < m) (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    |Real.log ‖x‖ - Real.log ‖y‖| ≤ ‖x - y‖ / m := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hm hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hm hy
  have key : ∀ x y : ℂ, 0 < ‖x‖ → m ≤ ‖y‖ → m ≤ ‖x‖ → Real.log ‖x‖ - Real.log ‖y‖ ≤ ‖x - y‖ / m := by
    intro x y hx0 hy hx
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hm hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    calc Real.log (‖x‖ / ‖y‖) ≤ ‖x‖ / ‖y‖ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (‖x‖ - ‖y‖) / ‖y‖ := by field_simp
      _ ≤ ‖x - y‖ / ‖y‖ := by gcongr; exact norm_sub_norm_le x y
      _ ≤ ‖x - y‖ / m := by gcongr
  rw [abs_le]
  constructor
  · have := key y x hy0 hx hy
    rw [norm_sub_rev] at this
    linarith
  · exact key x y hx0 hy hx

theorem ksw_point_compare {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ A ∈ kswPDSet c B, ∀ n : ℕ, 0 < n →
      ∀ t : ℝ, 0 ≤ t → t / n ≤ r₂ → ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 3 →
        ρ ≤ ‖ξ - 1‖ + 2 * Real.pi * t →
        ‖Complex.exp (kswLam A * t)‖ ≤ Real.exp (-(κ * t)) ∧
        ‖kswU A (2 * Real.pi * (t / n)) ^ n‖ ≤ Real.exp (-(κ * t)) ∧
        |Real.log ‖1 - ξ * kswU A (2 * Real.pi * (t / n)) ^ n‖ -
          Real.log ‖1 - ξ * Complex.exp (kswLam A * t)‖| ≤ K * (t ^ 2 / n) / ρ := by
  obtain ⟨κ, hκ, C, hC, r₂, hr₂, H⟩ := ksw_term_bounds B hc
  obtain ⟨c₀, hc₀, L⟩ := ksw_lower_one_sub hκ hC
  refine ⟨κ, hκ, C / c₀, by positivity, r₂, hr₂, ?_⟩
  intro A hA n hn t ht htn ξ hξ ρ hρ hρ3 hρt
  obtain ⟨h1, h2, h3, h4, h5⟩ := H A hA n hn t ht htn
  refine ⟨h2, h1, ?_⟩
  have l1 := L ξ _ t ρ hξ ht h1 h3 hρ3 hρt
  have l2 := L ξ _ t ρ hξ ht h2 h4 hρ3 hρt
  have hm : 0 < c₀ * ρ := by positivity
  have := ksw_log_norm_sub_le hm l1 l2
  refine this.trans ?_
  have h6 : ‖(1 - ξ * kswU A (2 * Real.pi * (t / n)) ^ n) - (1 - ξ * Complex.exp (kswLam A * t))‖ ≤
      C * (t ^ 2 / n) := by
    have : (1 - ξ * kswU A (2 * Real.pi * (t / n)) ^ n) - (1 - ξ * Complex.exp (kswLam A * t)) =
        -(ξ * (kswU A (2 * Real.pi * (t / n)) ^ n - Complex.exp (kswLam A * t))) := by ring
    rw [this, norm_neg, norm_mul, hξ, one_mul]; exact h5
  calc _ ≤ C * (t ^ 2 / n) / (c₀ * ρ) := by gcongr
    _ = _ := by field_simp

end

end TiltedIsing.KSWDraft
