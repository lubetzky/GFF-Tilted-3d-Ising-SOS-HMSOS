-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget

import Mathlib.Tactic

/-! # A common paired price for line and residual-entry birth channels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The line and cofactor prices of one complete Wick history fit the
same paired weight used by the color count. Here `line` and `gram` are
the ordinary line and residual-entry prices with the common field
ratio factored out. The cap `variation` enters multiplicatively,
so this comparison includes vanishing covariance change. -/
theorem item5_covarianceBirth_pairedChannelPrice_le
    (k p : ℕ) {uOld uNew U line gram changePrice variation : ℝ}
    (hOld : 0 ≤ uOld) (hNew : 0 ≤ uNew) (hU : 1 ≤ U)
    (hOldU : uOld ≤ U) (hNewU : uNew ≤ U)
    (hline : 0 ≤ line) (hgram : 0 ≤ gram)
    (hchange : 0 ≤ changePrice) (hprice : changePrice ≤ variation) :
    let u := max uOld uNew
    let lineBirth := (k : ℝ) * (changePrice * u ^ (k - 1) * line ^ k) * (uOld * gram) ^ p
    let cofactorBirth := if p = 0 then 0 else
      (uNew * line) ^ k * ((p : ℝ) ^ 2 * (changePrice * gram * (u * gram) ^ (p - 1)))
    lineBirth + cofactorBirth ≤
      variation * ((k : ℝ) + (p : ℝ) ^ 2) * ((U * line) ^ k * (U * gram) ^ p) := by
  intro u lineBirth cofactorBirth
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hu : 0 ≤ u := hOld.trans (le_max_left _ _)
  have huU : u ≤ U := max_le hOldU hNewU
  have hshort (n : ℕ) : u ^ (n - 1) ≤ U ^ n :=
    (pow_le_pow_left₀ hu huU _).trans (pow_le_pow_right₀ hU (Nat.sub_le _ _))
  have hvariation : 0 ≤ variation := hchange.trans hprice
  have hL : lineBirth ≤ variation * (k : ℝ) * ((U * line) ^ k * (U * gram) ^ p) := by
    have hline' : changePrice * u ^ (k - 1) * line ^ k ≤ variation * (U * line) ^ k := by
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact hshort k
    have hgram' : (uOld * gram) ^ p ≤ (U * gram) ^ p :=
      pow_le_pow_left₀ (mul_nonneg hOld hgram) (mul_le_mul_of_nonneg_right hOldU hgram) _
    calc
      _ ≤ (k : ℝ) * (variation * (U * line) ^ k) * (U * gram) ^ p := by
        unfold lineBirth
        gcongr
      _ = _ := by ring
  have hC : cofactorBirth ≤ variation * (p : ℝ) ^ 2 * ((U * line) ^ k * (U * gram) ^ p) := by
    by_cases hp : p = 0
    · simp [cofactorBirth, hp]
    have he : (p - 1) + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)
    have hgram' : gram * (u * gram) ^ (p - 1) ≤ (U * gram) ^ p := by
      rw [mul_pow, mul_left_comm, ← pow_succ', he, mul_pow]
      exact mul_le_mul_of_nonneg_right (hshort p) (pow_nonneg hgram _)
    have hline' : (uNew * line) ^ k ≤ (U * line) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hNew hline) (mul_le_mul_of_nonneg_right hNewU hline) _
    rw [show cofactorBirth = (uNew * line) ^ k *
        ((p : ℝ) ^ 2 * (changePrice * gram * (u * gram) ^ (p - 1))) from ite_eq_right hp]
    calc
      _ ≤ (U * line) ^ k * ((p : ℝ) ^ 2 * (variation * (U * gram) ^ p)) := by
        rw [mul_assoc changePrice]
        gcongr
      _ = _ := by ring
  exact (add_le_add hL hC).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3
