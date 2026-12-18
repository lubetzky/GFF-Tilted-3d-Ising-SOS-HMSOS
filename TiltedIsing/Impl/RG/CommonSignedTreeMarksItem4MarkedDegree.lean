-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LabelPartition
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Paying the marked complete labels from a strict degree reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A fixed polynomial in the child degree is paid by two strictly
separated geometric factors. The constant is chosen before the degree. -/
theorem item4_polynomial_paid_by_degree_reserve (d : ℕ) {q q' : ℝ}
    (hq : 0 < q) (hqq' : q < q') :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ d * q ^ n ≤ C * q' ^ n := by
  let a := q / q'
  have hq' := hq.trans hqq'
  have ha : 0 < a := div_pos hq hq'
  have ha₁ : a < 1 := (div_lt_one hq').2 hqq'
  have h := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖a‖ < 1 by rw [Real.norm_of_nonneg ha.le]; exact ha₁)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * a ^ (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  let f (n : ℕ) := ((n : ℝ) + 1) ^ d * a ^ n
  have hF : Summable f := by
    simpa only [f, pow_succ, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] using hshift.mul_right a⁻¹
  have hf (n : ℕ) : 0 ≤ f n := by dsimp only [f]; positivity
  let C := 1 + ∑' n, f n
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hf)
  refine ⟨C, hC, fun n => ?_⟩
  have hle : f n ≤ C :=
    (hF.le_tsum n (fun i _ => hf i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he : q ^ n = a ^ n * q' ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hq'.ne']
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hq'.le _)

/-- The complete labels in each exact colour mask cost only a fixed
geometric payment. The extra polynomial power may be used for the
line and cofactor occurrence counts. -/
theorem item4_completeLabelProfile_paid_by_degree_reserve
    (d : ℕ) {q q' : ℝ} (hq : 0 < q) (hqq' : q < q') :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : Fin n → Bool),
      ((n : ℝ) + 1) ^ d * q ^ n * ∑ a : Fin n → JetLeg, (item4CompleteLabelProfile c a).toReal ≤
        C * q' ^ n := by
  obtain ⟨C, hC, h⟩ := item4_polynomial_paid_by_degree_reserve (d + Fintype.card JetLeg) hq hqq'
  refine ⟨C, hC, fun n c => ?_⟩
  have hfin : ((n + 1 : ENNReal) ^ Fintype.card JetLeg) ≠ ⊤ := by simp
  have he a : item4CompleteLabelProfile c a ≠ ⊤ :=
    ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt
      ((item4CompleteLabelProfile_sum_le c).trans_lt (lt_top_iff_ne_top.mpr hfin))).ne
  have hsum :
      (∑ a, (item4CompleteLabelProfile c a).toReal) ≤ ((n : ℝ) + 1) ^ Fintype.card JetLeg := by
    rw [← ENNReal.toReal_sum (fun a _ => he a)]
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_add (by simp : (n : ENNReal) ≠ ⊤)
      ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] using
      ENNReal.toReal_mono hfin (item4CompleteLabelProfile_sum_le c)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hn := h n
  rw [pow_add] at hn
  exact (mul_right_comm _ _ _).le.trans hn

end TiltedIsing.Impl.RG.Packet3
