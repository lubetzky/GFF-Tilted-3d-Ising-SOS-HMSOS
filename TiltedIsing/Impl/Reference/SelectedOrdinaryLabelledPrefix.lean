-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Quartic amplitude from the already controlled restart prefix -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- At the entrance to step `j`, only increments already produced at
steps strictly before `j` enter the bound. The prefix guard used to
obtain those increments is the restart guard. The summable all-depth
increment export is not an input. -/
theorem ordinaryQuartic_prefix_norm_le_of_priorIncrements
    (q : ℕ → ℂ) {A B a x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (ha₁ : a < 1) (h₀ : ‖q 0‖ ≤ A*x) (j : ℕ)
    (hinc : ∀ k < j, ‖q (k+1) - q k‖ ≤ B*x*a^k) :
    ∀ k ≤ j, ‖q k‖ ≤ (A + B/(1-a))*x := by
  intro k hk
  have htel :
      ‖q k - q 0‖ ≤ ∑ l ∈ Finset.range k, ‖q (l+1) - q l‖ := by
    simpa only [Finset.sum_range_sub] using
      norm_sum_le (Finset.range k) (fun l => q (l+1) - q l)
  have hgeo : (∑ l ∈ Finset.range k, a^l) ≤ (1-a)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ha ha₁]
    exact (summable_geometric_of_lt_one ha ha₁).sum_le_tsum _ fun l _ => pow_nonneg ha l
  calc
    ‖q k‖ ≤ ‖q 0‖ + ‖q k - q 0‖ := by
      simpa only [add_sub_cancel, add_comm] using norm_add_le (q k - q 0) (q 0)
    _ ≤ A*x + ∑ l ∈ Finset.range k, B*x*a^l :=
      add_le_add h₀ (htel.trans (Finset.sum_le_sum fun l hl =>
        hinc l ((Finset.mem_range.mp hl).trans_le hk)))
    _ ≤ A*x + (B*x)*(1-a)⁻¹ := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeo (mul_nonneg hB hx))
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
