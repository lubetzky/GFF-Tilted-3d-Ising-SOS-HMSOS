-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryBranching
import Mathlib.Tactic

/-! # Summing the field-degree reserve

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A smaller choice of the normalization loss retains the
source `15/16` chain exponent and an explicit positive field-degree
reserve. This reserve pays polynomial choices of parameter/field marks.
The resulting degree and branching sums are uniform in finite cutoffs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The normalization loss can be chosen to preserve both the chain
exponent and a summable reserve linear in the external field degree. -/
theorem shortMemory_chain_and_degree_reserve (f : ℕ) (hf : Even f) (hf₂ : 2 ≤ f)
    {loss : ℝ} (hloss : loss ≤ 1 / 192) :
    15 / 16 + (f : ℝ) / 192 ≤
      (f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f := by
  by_cases h₂ : f = 2
  · subst f; norm_num [shortMemoryLocalizationGain]; linarith
  by_cases h₄ : f = 4
  · subst f; norm_num [shortMemoryLocalizationGain]; linarith
  have h₆ : 6 ≤ f := by obtain ⟨n, hn⟩ := hf; omega
  have h₆r : (6 : ℝ) ≤ f := by exact_mod_cast h₆
  have hm := mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg f : (0 : ℝ) ≤ f)
  simp only [shortMemoryLocalizationGain, if_neg h₂, if_neg h₄, Nat.cast_zero]
  nlinarith

/-- Any positive degree reserve pays every fixed polynomial number of
choices of field marks. The sum is over all degrees, so it also bounds
the even degrees and every finite degree cutoff used by the source. -/
theorem shortMemory_degree_marks_summable (δ : ℝ) (hδ : 0 < δ) (r : ℕ) :
    Summable (fun f : ℕ => ((f : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(δ * (f : ℝ)))) := by
  let a : ℝ := (2 : ℝ) ^ (-δ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos ha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r ha₁).comp_injective
    (show Function.Injective (fun f : ℕ => f + 1) from fun _ _ h => Nat.add_right_cancel h)
  have he (f : ℕ) : ((f : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(δ * (f : ℝ))) =
      a⁻¹ * (((f + 1 : ℕ) : ℝ) ^ r * a ^ (f + 1)) := by
    have hp : (2 : ℝ) ^ (-(δ * (f : ℝ))) = a ^ f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hp, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
  simpa only [he, Function.comp_def] using hs.mul_left a⁻¹

/-- A uniform numerical degree-sum bound, with arbitrary finite cutoffs,
including choices of one parameter derivative on a field occurrence. -/
theorem shortMemory_degree_marks_finite_sum_bound (δ : ℝ) (hδ : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ,
      (∑ f ∈ S, ((f : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(δ * (f : ℝ)))) ≤ C := by
  have hs := shortMemory_degree_marks_summable δ hδ r
  refine ⟨1 + ∑' f : ℕ, ((f : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(δ * (f : ℝ))), by positivity, ?_⟩
  intro S
  exact (hs.sum_le_tsum S (fun _ _ => by positivity)).trans (by linarith)

/-- Degree sums bounded by `D` at each skeleton vertex are absorbed into
a smaller endpoint-activity threshold. The summand still uses the actual
number of endpoints of every branching skeleton. -/
theorem shortMemory_branching_with_degree_reserve_summable (r : ℕ) (D ε : ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hsmall : 4 * Real.sqrt (D ^ 2 * ε) < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r * D ^ n *
      ∑ t ∈ shortMemorySkeletons n, ε ^ shortMemorySkeletonEndpoints t) := by
  have hD₀ : 0 ≤ D := by linarith
  have hs := shortMemory_branching_skeleton_summable r (D ^ 2 * ε) (by positivity) hsmall
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro n
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hmem := Finset.mem_filter.mp ht
  have hn := BinaryTree.mem_treesOfNumNodesEq.mp hmem.1
  have hcount : n ≤ 2 * shortMemorySkeletonEndpoints t := by
    simpa only [hn] using shortMemory_skeleton_vertex_count t hmem.2
  calc
    D ^ n * ε ^ shortMemorySkeletonEndpoints t ≤
      D ^ (2 * shortMemorySkeletonEndpoints t) * ε ^ shortMemorySkeletonEndpoints t := by
      gcongr
    _ = (D ^ 2 * ε) ^ shortMemorySkeletonEndpoints t := by rw [mul_pow, pow_mul]

end TiltedIsing.Impl.RG
