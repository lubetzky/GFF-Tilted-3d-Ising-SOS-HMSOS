-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightZeros
import Mathlib.Tactic

/-! # Exact zero set of the prescribed free dispersion (§5.5.3 [`sec:fixed-sector-limit`]) -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

/-- The prescribed positive-chirality momentum is strictly inside the fourth quadrant
of the momentum square (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeFermiMomentum_ranges (ρ : OpenDensitySimplex) :
    (0 < (freeFermiMomentum ρ).1 ∧ (freeFermiMomentum ρ).1 < Real.pi) ∧
      (-Real.pi < (freeFermiMomentum ρ).2 ∧ (freeFermiMomentum ρ).2 < 0) := by
  dsimp [freeFermiMomentum]
  have h₁ := openDensitySimplex_lt_one ρ 1
  have h₂ := openDensitySimplex_lt_one ρ 2
  have hp₁ := mul_pos Real.pi_pos (ρ.2.1 1)
  have hp₂ := mul_pos Real.pi_pos (ρ.2.1 2)
  have hl₁ := mul_pos Real.pi_pos (sub_pos.mpr h₁)
  have hl₂ := mul_pos Real.pi_pos (sub_pos.mpr h₂)
  constructor <;> constructor <;> nlinarith

/-- The two nontrivial free weights are positive (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeWeights_positive (ρ : OpenDensitySimplex) (i : Fin 3) : 0 < freeWeights ρ i := by
  have hs (j : Fin 3) : 0 < Real.sin (Real.pi * ρ.1 j) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ρ.2.1 j))
      (by nlinarith [openDensitySimplex_lt_one ρ j, Real.pi_pos])
  fin_cases i
  · change (0 : ℝ) < 1
    exact zero_lt_one
  · change 0 < Real.sin (Real.pi * ρ.1 1) / Real.sin (Real.pi * ρ.1 0)
    exact div_pos (hs 1) (hs 0)
  · change 0 < Real.sin (Real.pi * ρ.1 2) / Real.sin (Real.pi * ρ.1 0)
    exact div_pos (hs 2) (hs 0)

private theorem freeDispersion_zero_coordinates (w : Fin 3 → ℝ) (p : ℝ × ℝ)
    (hp : freeDispersion w p = 0) :
    1 + w 1 * Real.cos p.1 + w 2 * Real.cos p.2 = 0 ∧
      w 1 * Real.sin p.1 + w 2 * Real.sin p.2 = 0 := by
  have hr := congrArg Complex.re hp
  have hi := congrArg Complex.im hp
  simp only [freeDispersion, Complex.exp_ofReal_mul_I] at hr hi
  exact ⟨by simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using hr,
    by simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using hi⟩

private theorem freeDispersion_zero_cos (w : Fin 3 → ℝ) (p : ℝ × ℝ)
    (hb : 0 < w 1) (hc : 0 < w 2) (hp : freeDispersion w p = 0) :
    Real.cos p.1 = ((w 2) ^ 2 - 1 - (w 1) ^ 2) / (2 * w 1) ∧
      Real.cos p.2 = ((w 1) ^ 2 - 1 - (w 2) ^ 2) / (2 * w 2) := by
  obtain ⟨hr, hi⟩ := freeDispersion_zero_coordinates w p hp
  have h₁ : 1 + w 1 * Real.cos p.1 = -w 2 * Real.cos p.2 := by linarith
  have h₂ : w 1 * Real.sin p.1 = -w 2 * Real.sin p.2 := by linarith
  have hnorm₁ : (1 + w 1 * Real.cos p.1) ^ 2 + (w 1 * Real.sin p.1) ^ 2 = (w 2)^2 := by
    rw [h₁, h₂]
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  have h₃ : 1 + w 2 * Real.cos p.2 = -w 1 * Real.cos p.1 := by linarith
  have h₄ : w 2 * Real.sin p.2 = -w 1 * Real.sin p.1 := by linarith
  have hnorm₂ : (1 + w 2 * Real.cos p.2) ^ 2 + (w 2 * Real.sin p.2) ^ 2 = (w 1)^2 := by
    rw [h₃, h₄]
    nlinarith [Real.sin_sq_add_cos_sq p.1]
  constructor
  · rw [eq_div_iff (by positivity : 2 * w 1 ≠ 0)]
    nlinarith [Real.sin_sq_add_cos_sq p.1]
  · rw [eq_div_iff (by positivity : 2 * w 2 ≠ 0)]
    nlinarith [Real.sin_sq_add_cos_sq p.2]

/-- There are exactly two prescribed zeros in the momentum square. The proof compares the
cosines of an arbitrary zero with those of the known prescribed zero, then uses the imaginary
part to select the two opposite sign patterns (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeDispersion_zero_iff (ρ : OpenDensitySimplex) (k : ℝ × ℝ)
    (hk : k ∈ momentumSquare) :
    freeDispersion (freeWeights ρ) k = 0 ↔
      k = freeFermiMomentum ρ ∨ k = -freeFermiMomentum ρ := by
  constructor
  · intro hz
    let p := freeFermiMomentum ρ
    have hb := freeWeights_positive ρ 1
    have hc := freeWeights_positive ρ 2
    have hp := freeFermiMomentum_ranges ρ
    change (0 < p.1 ∧ p.1 < Real.pi) ∧ (-Real.pi < p.2 ∧ p.2 < 0) at hp
    have hcos := freeDispersion_zero_cos _ k hb hc hz
    have hcosp := freeDispersion_zero_cos _ p hb hc (freeDispersion_prescribed_zeros ρ).1
    have h₁ : |k.1| = p.1 := by
      apply Real.strictAntiOn_cos.injOn
      · exact ⟨abs_nonneg _, abs_le.mpr hk.1⟩
      · exact ⟨hp.1.1.le, hp.1.2.le⟩
      · rw [Real.cos_abs, hcos.1, hcosp.1]
    have h₂ : |k.2| = -p.2 := by
      apply Real.strictAntiOn_cos.injOn
      · exact ⟨abs_nonneg _, abs_le.mpr hk.2⟩
      · exact ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
      · rw [Real.cos_abs, Real.cos_neg, hcos.2, hcosp.2]
    have hk₁ := eq_or_eq_neg_of_abs_eq h₁
    have hk₂ := eq_or_eq_neg_of_abs_eq h₂
    have hi := (freeDispersion_zero_coordinates _ k hz).2
    have hs₁ : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    have hs₂ : Real.sin p.2 < 0 := by
      have h : 0 < Real.sin (-p.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.2.2]) (by linarith [hp.2.1])
      rw [Real.sin_neg] at h
      linarith
    rcases hk₁ with h₁ | h₁ <;> rcases hk₂ with h₂ | h₂
    · rw [h₁, h₂, Real.sin_neg] at hi
      nlinarith [mul_pos hb hs₁, mul_neg_of_pos_of_neg hc hs₂]
    · left
      exact Prod.ext h₁ (by simpa using h₂)
    · right
      exact Prod.ext h₁ (by simpa using h₂)
    · rw [h₁, h₂, neg_neg, Real.sin_neg] at hi
      nlinarith [mul_pos hb hs₁, mul_neg_of_pos_of_neg hc hs₂]
  · rintro (rfl | rfl)
    · exact (freeDispersion_prescribed_zeros ρ).1
    · exact (freeDispersion_prescribed_zeros ρ).2

end TiltedIsing.Impl.Transfer
