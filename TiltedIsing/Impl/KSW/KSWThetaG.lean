-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaPoint

/-! # KSW Lemma 6.5, part 8: the column function against the model at lattice points -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

theorem ksw_g_point {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ A ∈ kswPDSet c B, ∀ n : ℕ, 0 < n →
      ∀ (φ ψ φ₀ : ℝ) (d : ℤ), φ₀ = φ + d → 0 < φ₀ → φ₀ ≤ 1 → ∀ S : Finset ℝ,
      (∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2) →
      0 < kswDist φ ψ → ∀ m : ℤ, |φ₀ + m| / n ≤ r₃ →
        ‖Complex.exp (2 * Real.pi * Complex.I * shape A * ((|φ₀ + m| : ℝ) : ℂ))‖ ≤
          Real.exp (-(κ * |φ₀ + m|)) ∧
        |((∑ s ∈ S, kswPrect A ((φ₀ + m) / n) s) - n * kswIntPrect A ((φ₀ + m) / n)) -
          kswTwoSided (kswModA (shape A) ψ φ₀) (kswModB (shape A) ψ φ₀) m| ≤
          K * (|φ₀ + m| ^ 2 / n) / kswDist φ ψ := by
  by_cases hB : 0 ≤ B
  swap
  · refine ⟨1, one_pos, 0, le_rfl, 1, one_pos, fun A hA => ?_⟩
    exfalso; apply hB
    exact (abs_nonneg _).trans (hA.2.1 0 0)
  obtain ⟨κ, hκ, K, hK, r₂, hr₂, H⟩ := ksw_point_compare B hc
  have hr1 := ksw_kswR1_pos hc hB
  refine ⟨κ, hκ, 2 * K, by positivity, min r₂ (kswR1 c B), lt_min hr₂ hr1, ?_⟩
  intro A hA n hn φ ψ φ₀ d hφ₀ h0 h1 S hS hd m hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := φ₀ + m with hx
  set ρ := kswDist φ ψ with hρ
  have hρ3 := ksw_dist_le_three φ ψ
  have hxr : |x| / n ≤ min r₂ (kswR1 c B) := hm
  have hxr1 : |x| / n ≤ r₂ := hxr.trans (min_le_left _ _)
  have hxr2 : |x| / n ≤ kswR1 c B := hxr.trans (min_le_right _ _)
  have hr40 : kswR1 c B ≤ 1 / 40 := ksw_R1_le hc hA
  have hrabs : |x / n| ≤ kswR1 c B := by rw [abs_div, abs_of_pos hn0]; exact hxr2
  have hxd : x = (((d + m : ℤ) : ℝ)) + φ := by rw [hx, hφ₀]; push_cast; ring
  -- no zero in the column
  have hne : ∀ s ∈ S, kswModelSymbol A (kswCirc (2 * Real.pi * (x / n))) (kswCirc (2 * Real.pi * s)) ≠ 0 := by
    intro s hs
    obtain ⟨⟨j, hj⟩, hs1, hs2⟩ := (hS s).1 hs
    refine ksw_symbol_ne_zero hc hA hn0 hd ⟨d + m, ?_⟩ ⟨j, ?_⟩ (hrabs.trans hr40) hs1 hs2
    · rw [div_mul_cancel₀ _ hn0.ne']; linarith [hxd]
    · rw [hj]; field_simp
  have hcol := ksw_column_sum' hc hA hn hS hrabs hne
  have hg : (∑ s ∈ S, kswPrect A (x / n) s) - n * kswIntPrect A (x / n) =
      2 * Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * kswU A (2 * Real.pi * (x / n)) ^ n‖ := by
    rw [hcol]; ring
  rw [hg]
  have hdb := ksw_dist_bound (φ := φ) (ψ := ψ) (d + m) (x := x) (by have := hxd; push_cast at this ⊢; linarith)
  have hξ : ‖kswCirc (2 * Real.pi * ψ)‖ = 1 := ksw_norm_circ _
  have hξ' : ‖kswCirc (-(2 * Real.pi * ψ))‖ = 1 := ksw_norm_circ _
  have hdist_eq : ‖kswCirc (-(2 * Real.pi * ψ)) - 1‖ = ‖kswCirc (2 * Real.pi * ψ) - 1‖ := by
    rw [← ksw_circ_conj, ← Complex.norm_conj]; simp [map_sub]
  rcases le_or_gt 0 m with hm0 | hm0
  · -- m ≥ 0
    have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    have hxpos : 0 ≤ x := by rw [hx]; linarith
    have hax : |x| = x := abs_of_nonneg hxpos
    obtain ⟨hl1, hl2, hl3⟩ := H A hA n hn x hxpos (by rw [← hax]; exact hxr1)
      (kswCirc (2 * Real.pi * ψ)) hξ ρ hd hρ3 (by rw [← hax]; exact hdb)
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * shape A * ((|x| : ℝ) : ℂ))‖ ≤
        Real.exp (-(κ * |x|)) := by
      rw [hax, ← ksw_conj_exp_lam A x, Complex.norm_conj]; exact hl1
    refine ⟨hexp, ?_⟩
    have hF : kswTwoSided (kswModA (shape A) ψ φ₀) (kswModB (shape A) ψ φ₀) m =
        2 * Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * Complex.exp (kswLam A * (x : ℂ))‖ := by
      have hc' : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
      simp only [kswTwoSided, if_pos hm0, kswModA]
      rw [show φ₀ + ((m.toNat : ℕ) : ℝ) = x by rw [hc', hx], ksw_modA_norm]
    rw [hF, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), hax]
    calc 2 * |Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * kswU A (2 * Real.pi * (x / n)) ^ n‖ -
          Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * Complex.exp (kswLam A * (x : ℂ))‖|
        ≤ 2 * (K * (x ^ 2 / n) / ρ) := by
          have := hl3
          rw [show x / (n : ℝ) = x / n from rfl] at this
          gcongr
      _ = 2 * K * (x ^ 2 / n) / ρ := by ring
  · -- m < 0
    have hm0' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have hxneg : x ≤ 0 := by rw [hx]; linarith
    have hax : |x| = -x := abs_of_nonpos hxneg
    have ht0 : 0 ≤ -x := by linarith
    obtain ⟨hl1, hl2, hl3⟩ := H A hA n hn (-x) ht0 (by rw [← hax]; exact hxr1)
      (kswCirc (-(2 * Real.pi * ψ))) hξ' ρ hd hρ3 (by rw [← hax, hdist_eq]; exact hdb)
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * shape A * ((|x| : ℝ) : ℂ))‖ ≤
        Real.exp (-(κ * |x|)) := by
      rw [hax, ← ksw_conj_exp_lam A (-x), Complex.norm_conj]; exact hl1
    refine ⟨hexp, ?_⟩
    have hF : kswTwoSided (kswModA (shape A) ψ φ₀) (kswModB (shape A) ψ φ₀) m =
        2 * Real.log ‖1 - kswCirc (-(2 * Real.pi * ψ)) * Complex.exp (kswLam A * ((-x : ℝ) : ℂ))‖ := by
      have hneg : ¬ (0 ≤ m) := by omega
      have hc' : (((-m - 1).toNat : ℕ) : ℝ) = -(m : ℝ) - 1 := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ -m - 1)
        have h2 : (((-m - 1).toNat : ℕ) : ℤ) = -m - 1 := this
        have h3 := congrArg (Int.cast (R := ℝ)) h2
        push_cast at h3; linarith
      simp only [kswTwoSided, if_neg hneg, kswModB]
      rw [show (((-m - 1).toNat : ℕ) : ℝ) + 1 - φ₀ = -x by rw [hc', hx]; ring, ksw_modB_norm]
    have hUn : ‖1 - kswCirc (2 * Real.pi * ψ) * kswU A (2 * Real.pi * (x / n)) ^ n‖ =
        ‖1 - kswCirc (-(2 * Real.pi * ψ)) * kswU A (2 * Real.pi * (-x / n)) ^ n‖ := by
      have h1 : 2 * Real.pi * (x / n) = -(2 * Real.pi * (-x / n)) := by ring
      rw [h1, kswU_neg, ← Complex.norm_conj]
      simp only [map_sub, map_one, map_mul, map_pow, ksw_circ_conj, Complex.conj_conj]
    rw [hF, hUn, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), hax]
    calc 2 * |Real.log ‖1 - kswCirc (-(2 * Real.pi * ψ)) * kswU A (2 * Real.pi * (-x / n)) ^ n‖ -
          Real.log ‖1 - kswCirc (-(2 * Real.pi * ψ)) * Complex.exp (kswLam A * ((-x : ℝ) : ℂ))‖|
        ≤ 2 * (K * ((-x) ^ 2 / n) / ρ) := by gcongr
      _ = 2 * K * ((-x) ^ 2 / n) / ρ := by ring

end

end TiltedIsing.KSWDraft
