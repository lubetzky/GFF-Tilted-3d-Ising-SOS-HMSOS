-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardBelowVolume
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The volume-scale stop leaves every shell in its preceding prefix
above the range required by the differentiated torus line bounds. -/
theorem ward_horizon_at_volume_with_active_prefix
    (c L : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (H : ℕ)
    (hH : Real.pi / (2*c) < L / (2 : ℝ)^H) :
    ∃ N > H, Real.pi / (4*c) < L / (2 : ℝ)^N ∧
      L / (2 : ℝ)^N ≤ Real.pi / (2*c) ∧
      ∀ j < N, 1 ≤ ((2 : ℝ)^j)⁻¹ * L := by
  obtain ⟨N, hN, hLow, hHigh⟩ := ward_horizon_at_volume c L hc H hH
  refine ⟨N, hN, hLow, hHigh, ?_⟩
  intro j hj
  have hPos : 0 < L / (2 : ℝ)^N := (by positivity : 0 < Real.pi / (4*c)).trans hLow
  have hPow : (2 : ℝ)^j * 2 ≤ (2 : ℝ)^N := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj)
  have hScale : 2 * (L / (2 : ℝ)^N) ≤ L / (2 : ℝ)^j := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (L / (2 : ℝ)^N) * ((2 : ℝ)^j * 2) := by ring
      _ ≤ (L / (2 : ℝ)^N) * (2 : ℝ)^N := mul_le_mul_of_nonneg_left hPow hPos.le
      _ = L := div_mul_cancel₀ _ (by positivity)
  rw [← div_eq_inv_mul]
  have hOne : (1 : ℝ) ≤ 2 * (Real.pi / (4*c)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  exact hOne.trans ((mul_lt_mul_of_pos_left hLow (by norm_num)).le.trans hScale)

/-- A quantitative winding forcing closes the ordinary comparison up
to the chosen terminal depth. The same margin is used to invoke each
step, including when the depth depends on the period. -/
theorem wardHorizon_difference_le_of_windingStep
    (L a B τ : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hτ₁ : τ < 1) (N : ℕ) (Δ : ℕ → ℝ≥0∞) (margin : ℝ≥0∞) :
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let tail (j : ℕ) := Real.exp (-a * Real.sqrt (L*R j))
    ENNReal.ofReal (B/(1-τ)) ≤ margin →
    Δ 0 ≤ ENNReal.ofReal (B * tail 0) →
    (∀ j < N, Δ j ≤ margin →
      Δ (j+1) ≤ ENNReal.ofReal τ * Δ j + ENNReal.ofReal (B * tail (j+1))) →
    ∀ j ≤ N, Δ j ≤ ENNReal.ofReal (B/(1-τ) * tail j) := by
  intro R tail hMargin hZero hStep
  let M := B/(1-τ)
  have hden : 0 < 1-τ := sub_pos.mpr hτ₁
  have hM : 0 ≤ M := div_nonneg hB hden.le
  have hB' : B ≤ M := by
    dsimp only [M]
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hB hτ]
  have hTail (j : ℕ) : tail j ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Real.sqrt_nonneg _))
  have hInc (j : ℕ) : tail j ≤ tail (j+1) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hL
    dsimp only [R]
    exact (inv_le_inv₀ (by positivity : 0 < (2 : ℝ)^(j+1)) (by positivity : 0 < (2 : ℝ)^j)).mpr
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  have hSum : τ*M + B = M := by
    dsimp only [M]
    field_simp
    ring
  intro j hj
  induction j with
  | zero => exact hZero.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB' (Real.exp_pos _).le))
  | succ j ih =>
    have hPrev := ih (Nat.le_of_succ_le hj)
    have hStay : Δ j ≤ margin := hPrev.trans
      ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hM (hTail j))).trans hMargin)
    calc
      _ ≤ ENNReal.ofReal τ * Δ j + ENNReal.ofReal (B*tail (j+1)) :=
        hStep j (Nat.lt_of_succ_le hj) hStay
      _ ≤ ENNReal.ofReal τ * ENNReal.ofReal (M*tail (j+1)) + ENNReal.ofReal (B*tail (j+1)) :=
        add_le_add (mul_le_mul' le_rfl (hPrev.trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hInc j) hM)))) le_rfl
      _ = ENNReal.ofReal (M*tail (j+1)) := by
        rw [← ENNReal.ofReal_mul hτ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [← mul_assoc, ← add_mul, hSum]

end TiltedIsing.Impl.RG.Weak51.WardMerger
