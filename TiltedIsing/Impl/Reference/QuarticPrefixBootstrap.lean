-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticBootstrap
import Mathlib.Tactic

/-! # Finite-prefix increment bootstrap for the native restart -/

public section

namespace TiltedIsing.Impl.Reference

/-- The quartic bootstrap can close a finite receiving prefix using only the
increment inequalities on its already constructed shells. In particular a
bound on a quartic at the next receiving stop requires no shell at that stop. -/
theorem packet7C3_quarticBootstrap_of_prefixIncrementInequality_upTo
    (q : ℕ → ℂ) (J : ℕ) {a b A C ε d : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 ≤ b) (hba : b < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hq₀ : ‖q 0‖ ≤ A * d)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * d ≤ ε)
    (hstep : ∀ j < J, (∀ k ≤ j, ‖q k‖ ≤ ε) →
      ‖q (j + 1) - q j‖ ≤ C * (d + ‖q j‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖q (k + 1) - q k‖) :
    (∀ j ≤ J, ‖q j‖ ≤ (A + 2 * C * (1 + ε * A) / (1 - a)) * d) ∧
    (∀ j < J, ‖q (j + 1) - q j‖ ≤ 2 * C * (1 + ε * A) * d * a ^ j) := by
  let p (j : ℕ) := q (min j J)
  have hp (j : ℕ) (hj : j ≤ J) : p j = q j := by simp [p, min_eq_left hj]
  have h := packet7C3_quarticBootstrap_of_prefixIncrementInequality p ha ha' hb hba hA hC hε hd
    (by simpa only [hp 0 (Nat.zero_le J)] using hq₀) hfeedback hsmall
  have hRun := h (by
    intro j hj
    by_cases hjJ : j < J
    · have hMem : ∀ k ∈ Finset.range j, ‖q (k+1) - q k‖ = ‖p (k+1) - p k‖ := by
        intro k hk
        have hk' := (Finset.mem_range.mp hk).trans hjJ
        rw [hp (k+1) (Nat.succ_le_of_lt hk'), hp k hk'.le]
      rw [hp (j+1) (Nat.succ_le_of_lt hjJ), hp j hjJ.le]
      refine (hstep j hjJ (fun k hk => (hp k (hk.trans hjJ.le)) ▸ hj k hk)).trans_eq ?_
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [hMem k hk]
    · have hJ := Nat.le_of_not_gt hjJ
      rw [show p (j+1) = p j by simp [p, min_eq_right hJ, min_eq_right (hJ.trans (Nat.le_succ j))],
        sub_self, norm_zero]
      positivity)
  have hInc (j : ℕ) (hj : j < J) :
      ‖q (j+1) - q j‖ ≤ 2*C*(1+ε*A)*d*a^j := by
    simpa only [hp (j+1) (Nat.succ_le_of_lt hj), hp j hj.le] using (hRun j).2
  refine ⟨?_, hInc⟩
  intro j hj
  let M := 2*C*(1+ε*A)*d
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    ‖q j‖ ≤ ‖q 0‖ + ∑ k ∈ Finset.range j, ‖q (k+1) - q k‖ := by
      have hs := norm_sum_le (Finset.range j) (fun k => q (k+1) - q k)
      rw [Finset.sum_range_sub q] at hs
      calc
        ‖q j‖ = ‖q 0 + (q j - q 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖q 0‖ + ‖q j - q 0‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right hs _
    _ ≤ A*d + ∑ k ∈ Finset.range j, M*a^k :=
      add_le_add hq₀ (Finset.sum_le_sum fun k hk => hInc k ((Finset.mem_range.mp hk).trans_le hj))
    _ ≤ A*d + M*(1-a)⁻¹ := by
      rw [← Finset.mul_sum]
      apply add_le_add_right (mul_le_mul_of_nonneg_left _ hM)
      rw [← tsum_geometric_of_lt_one ha.le ha']
      exact (summable_geometric_of_lt_one ha.le ha').sum_le_tsum _ (fun k _ => pow_nonneg ha.le k)
    _ = _ := by dsimp [M]; simp only [div_eq_mul_inv]; ring

end TiltedIsing.Impl.Reference
