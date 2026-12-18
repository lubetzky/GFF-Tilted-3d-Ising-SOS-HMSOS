-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryExponents
import Mathlib.Tactic

/-! # Summing positions of marks on a short-memory path

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The reserve between `α=7/8` and `ϑ=3/4`
pays any fixed polynomial number of choices of marks on the path.
This result does not replace the branching-tree and field-degree sums.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Polynomial losses from choices of marks on a path are paid by the
strict exponent reserve, uniformly in path length. This includes one
parameter derivative and all finite degree/range truncations. -/
theorem shortMemory_polynomial_mark_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      ((d : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) ≤
        C * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) := by
  let a : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos ha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ht : Summable (fun d : ℕ => ((d : ℝ) + 1) ^ r * a ^ d) := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r ha₁).comp_injective
      (show Function.Injective (fun d : ℕ => d + 1) from fun _ _ h => Nat.add_right_cancel h)
    have he (d : ℕ) : ((d : ℝ) + 1) ^ r * a ^ d =
        a⁻¹ * (((d + 1 : ℕ) : ℝ) ^ r * a ^ (d + 1)) := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
    simpa only [he, Function.comp_def] using hs.mul_left a⁻¹
  let C := 1 + ∑' d : ℕ, ((d : ℝ) + 1) ^ r * a ^ d
  have hn (d : ℕ) : 0 ≤ ((d : ℝ) + 1) ^ r * a ^ d := by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro d
  have hb : ((d : ℝ) + 1) ^ r * a ^ d ≤ C := by
    exact (ht.le_tsum d (fun i _ => hn i)).trans (by dsimp [C]; linarith)
  have he : (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ))) =
      a ^ d * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    unfold recursionDerivativeExponent shortMemoryExponent
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by norm_num) _)

/-- Summing the location of a single parameter mark along a path preserves
short memory. The sum is over actual choices `0,…,d`, not a presumed
bound on their number. -/
theorem shortMemory_one_mark_path_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (∑ _k ∈ Finset.range (d + 1),
        (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ)))) ≤
          C * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) := by
  obtain ⟨C, hC, hb⟩ := shortMemory_polynomial_mark_bound 1
  refine ⟨C, hC, ?_⟩
  intro d
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, pow_one] using hb d

end TiltedIsing.Impl.RG
