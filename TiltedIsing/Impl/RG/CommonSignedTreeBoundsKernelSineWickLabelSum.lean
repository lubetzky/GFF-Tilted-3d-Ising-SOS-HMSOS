-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFixedTrimRows

import Mathlib.Tactic

/-! # Summing the complete labels of the fixed trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The sampler branch count is uniform in the degree. When the filter
is nonempty the input degree is at most four. -/
theorem wickSineTrimBranches_card_le {n : ℕ} (a : Fin n → JetLeg) :
    (wickSineTrimBranches a).card ≤ 4 * Fintype.card JetMultiIndex := by
  by_cases h : (wickSineTrimBranches a).Nonempty
  · obtain ⟨u, hu⟩ := h
    have hn := (wickSineTrimBranches_order hu).1
    calc
      _ ≤ Fintype.card (Fin n × JetMultiIndex) := Finset.card_le_univ _
      _ = n * Fintype.card JetMultiIndex := by rw [Fintype.card_prod, Fintype.card_fin]
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

/-- Complete-label summation transports the actual per-label fixed
trim bound to one product of child budgets. The common coefficient
can include the engineering, selected-line, Gram, occurrence and
sibling factors. Summing complete labels incurs no additional factor. -/
theorem wickSineFixedTrim_sum_completeLabels_le_of_rows
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (M : (Fin (q + q + n) → JetLeg) → ENNReal)
    (A : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → ℝ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : ∀ i l, 0 ≤ A i l)
    (hM : ∀ α, M α ≤
      ENNReal.ofReal ((1 + C * (wickSineTrimBranches (α ∘ Fin.natAdd (q + q))).card) *
        B * ∏ i, A i (fun j => α ((d.words i).get j)))) :
    (∑ α, M α) ≤ ENNReal.ofReal
      ((1 + C * (4 * Fintype.card JetMultiIndex : ℕ)) * B * ∏ i, ∑ a, A i a) := by
  let L := 1 + C * (4 * Fintype.card JetMultiIndex : ℕ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let F (α : Fin (q + q + n) → JetLeg) := ∏ i, A i (fun j => α ((d.words i).get j))
  have hF α : 0 ≤ F α := Finset.prod_nonneg (fun i _ => hA i _)
  calc
    _ ≤ ∑ α, ENNReal.ofReal ((L * B) * F α) := by
      apply Finset.sum_le_sum
      intro α _
      apply (hM α).trans
      apply ENNReal.ofReal_le_ofReal
      have hcard : ((wickSineTrimBranches (α ∘ Fin.natAdd (q + q))).card : ℝ) ≤
          ((4 * Fintype.card JetMultiIndex : ℕ) : ℝ) := by
        exact_mod_cast wickSineTrimBranches_card_le (α ∘ Fin.natAdd (q + q))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hcard hC) _) hB) (hF α)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (mul_nonneg hL hB) (hF α)),
        ← Finset.mul_sum, wickCompleteLabels_sum_product d A]

end TiltedIsing.Impl.RG.Packet3
