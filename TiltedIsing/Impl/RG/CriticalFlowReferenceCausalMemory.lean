-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Short memory in the causal scalar feedback

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The scale index below is the difference between
the output scale and the marked history coordinate. The missing
scale in the feedback term is the difference between (z_{l}) and
the output (z_{j+1}).
-/

public section
namespace TiltedIsing.Impl.RG

/-- A one-step delay in the scalar feedback costs one inverse power
of the slower decay rate. A feedback kernel of weighted mass at most
one half preserves the slower rate with constant two. -/
theorem criticalReferenceCausalMemory_le_of_recurrence
    (d : ℕ → ℝ) {a b A E : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hsmall : E * (1 - a / b)⁻¹ ≤ b / 2)
    (hstep : ∀ n,
      d n ≤ A * a ^ n + E * ∑ l ∈ Finset.range n, a ^ (n - 1 - l) * d l) :
    ∀ n, d n ≤ 2 * A * b ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h := hstep 0
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h ⊢
      linarith
    | succ n =>
      have hs :
          (∑ l ∈ Finset.range (n + 1), a ^ (n - l) * d l) ≤
            (2 * A) * ((1 - a / b)⁻¹ * b ^ n) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (criticalBeta_memory_sum_le ha hb hab n) (by positivity))
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro l hl
        calc
          _ ≤ a ^ (n - l) * (2 * A * b ^ l) :=
            mul_le_mul_of_nonneg_left (ih l (Finset.mem_range.mp hl)) (pow_nonneg ha _)
          _ = _ := by ring
      calc
        d (n + 1) ≤ A * a ^ (n + 1) + E *
            ∑ l ∈ Finset.range (n + 1), a ^ (n - l) * d l := hstep (n + 1)
        _ ≤ A * b ^ (n + 1) + E * ((2 * A) * ((1 - a / b)⁻¹ * b ^ n)) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) hA)
            (mul_le_mul_of_nonneg_left hs hE)
        _ = A * b ^ (n + 1) + 2 * A * (E * (1 - a / b)⁻¹) * b ^ n := by ring
        _ ≤ A * b ^ (n + 1) + 2 * A * (b / 2) * b ^ n :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * A)) (pow_nonneg hb.le n))
        _ = 2 * A * b ^ (n + 1) := by rw [pow_succ]; ring

end TiltedIsing.Impl.RG

