-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # KSW Lemma 6.5, part 10: final error arithmetic -/

@[expose] public section

namespace TiltedIsing.KSWDraft

noncomputable section

theorem ksw_exp_decay_T {κ T : ℝ} (hκ : 0 < κ) (hT : 1 ≤ T) :
    Real.exp (-(κ * (T - 1))) ≤ 2 * Real.exp κ / κ ^ 2 / T ^ 2 := by
  have h1 : (κ * T) ^ 2 / 2 ≤ Real.exp (κ * T) := by
    have := Real.quadratic_le_exp_of_nonneg (x := κ * T) (by positivity)
    nlinarith [sq_nonneg (κ * T)]
  have h2 : Real.exp (-(κ * (T - 1))) = Real.exp κ / Real.exp (κ * T) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h2, div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hk := Real.exp_pos κ
  calc Real.exp κ * (κ ^ 2 * T ^ 2) = 2 * Real.exp κ * ((κ * T) ^ 2 / 2) := by ring
    _ ≤ 2 * Real.exp κ * Real.exp (κ * T) := by gcongr
    _ = _ := by ring

theorem ksw_final_arith {Kg κ T ρ : ℝ} (hKg : 0 ≤ Kg) (hκ : 0 < κ) (hT : 1 ≤ T) (hρ : 0 < ρ)
    (hρ3 : ρ ≤ 3) :
    (2 * T + 2) * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ) +
      2 / 3 * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ + 4 * Real.exp (-(κ * (T - 1)))) +
      2 * (4 * Real.exp (-(κ * (T - 1))) / (1 - Real.exp (-κ))) ≤
    (20 * Kg + 3 * (8 / 3 + 8 / (1 - Real.exp (-κ))) * (2 * Real.exp κ / κ ^ 2)) / (T ^ 2 * ρ) := by
  have hq : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq1 : 0 < 1 - Real.exp (-κ) := by linarith
  have hE := ksw_exp_decay_T hκ hT
  set E := Real.exp (-(κ * (T - 1))) with hEdef
  set CE := 2 * Real.exp κ / κ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hT0 : 0 < T := by linarith
  have hT2 : 0 < T ^ 2 := by positivity
  -- polynomial part
  have h1 : (2 * T + 2 + 2 / 3) * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ) ≤ 20 * Kg / (T ^ 2 * ρ) := by
    have h2 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : 2 * T + 2 + 2 / 3 ≤ 5 * T := by linarith
    have h4 : (T + 1) ^ 2 / T ^ 5 ≤ 4 * T ^ 2 / T ^ 5 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h5 : 4 * T ^ 2 / T ^ 5 = 4 / T ^ 3 := by field_simp
    calc (2 * T + 2 + 2 / 3) * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ)
        ≤ (5 * T) * (Kg * (4 / T ^ 3) / ρ) := by
          have h9 : Kg * ((T + 1) ^ 2 / T ^ 5) / ρ ≤ Kg * (4 / T ^ 3) / ρ := by
            rw [← h5]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hKg) hρ.le
          exact mul_le_mul h3 h9 (by positivity) (by positivity)
      _ = 20 * Kg / (T ^ 2 * ρ) := by field_simp; ring
  -- exponential part
  have hρ1 : 1 ≤ 3 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have h6 : (8 / 3 + 8 / (1 - Real.exp (-κ))) * E ≤
      3 * (8 / 3 + 8 / (1 - Real.exp (-κ))) * CE / (T ^ 2 * ρ) := by
    have hc0 : 0 ≤ 8 / 3 + 8 / (1 - Real.exp (-κ)) := by positivity
    calc (8 / 3 + 8 / (1 - Real.exp (-κ))) * E ≤ (8 / 3 + 8 / (1 - Real.exp (-κ))) * (CE / T ^ 2) := by
          gcongr
      _ = (8 / 3 + 8 / (1 - Real.exp (-κ))) * CE / T ^ 2 := by ring
      _ ≤ (8 / 3 + 8 / (1 - Real.exp (-κ))) * CE / T ^ 2 * (3 / ρ) := by
          have : 0 ≤ (8 / 3 + 8 / (1 - Real.exp (-κ))) * CE / T ^ 2 := by positivity
          nlinarith
      _ = _ := by field_simp
  have h7 : 2 / 3 * (4 * E) + 2 * (4 * E / (1 - Real.exp (-κ))) =
      (8 / 3 + 8 / (1 - Real.exp (-κ))) * E := by ring
  have h8 : (2 * T + 2) * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ) +
      2 / 3 * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ + 4 * E) +
      2 * (4 * E / (1 - Real.exp (-κ))) =
      (2 * T + 2 + 2 / 3) * (Kg * ((T + 1) ^ 2 / T ^ 5) / ρ) +
      (2 / 3 * (4 * E) + 2 * (4 * E / (1 - Real.exp (-κ)))) := by ring
  rw [h8, h7]
  calc _ ≤ 20 * Kg / (T ^ 2 * ρ) + 3 * (8 / 3 + 8 / (1 - Real.exp (-κ))) * CE / (T ^ 2 * ρ) :=
        add_le_add h1 h6
    _ = _ := by ring

end

end TiltedIsing.KSWDraft
