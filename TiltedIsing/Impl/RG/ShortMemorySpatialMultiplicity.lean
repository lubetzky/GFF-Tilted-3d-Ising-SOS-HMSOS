-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialContraction
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! # Distinct occurrence and branching-order factorials

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Fermionic contraction labels are occurrences, so choosing
k ordered, distinct slots out of f costs a descending factorial, including
when several occurrences have the same physical site. The exponential
kernel factorial leaves exactly the factorial of the unused fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The exponential-series field factorial pays all ordered choices of
distinct contracted occurrences, leaving the unused-field factorial.
This is an equality, not a bound that discards contraction multiplicity.
-/
theorem shortMemory_distinct_occurrence_factorial (f k : ℕ) (hk : k ≤ f) :
    (∑ _label : Fin k ↪ Fin f, (Nat.factorial f : ℝ)⁻¹) =
      (Nat.factorial (f - k) : ℝ)⁻¹ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (Nat.factorial (f - k) : ℝ) * (f.descFactorial k : ℝ) =
      (Nat.factorial f : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hf : (Nat.factorial f : ℝ) ≠ 0 := by positivity
  have hfk : (Nat.factorial (f - k) : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- A restriction on contraction labels only decreases the positive
factorial weight, including any local color/vertex compatibility tests.
-/
theorem shortMemory_restricted_occurrence_factorial (f k : ℕ) (hk : k ≤ f)
    (S : Finset (Fin k ↪ Fin f)) :
    (∑ _label ∈ S, (Nat.factorial f : ℝ)⁻¹) ≤
      (Nat.factorial (f - k) : ℝ)⁻¹ := by
  rw [← shortMemory_distinct_occurrence_factorial f k hk]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => by positivity)

/-- After extracting the unused-field factorial, the total remaining
occurrence-label weight is at most one. This holds for every compatibility
restriction on the distinct occurrence injections. -/
theorem shortMemory_restricted_occurrence_normalized (f k : ℕ) (hk : k ≤ f)
    (S : Finset (Fin k ↪ Fin f)) :
    (∑ _label ∈ S,
      (Nat.factorial (f - k) : ℝ) / (Nat.factorial f : ℝ)) ≤ 1 := by
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (Nat.factorial (f - k) : ℝ) * (Nat.factorial (f - k) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (shortMemory_restricted_occurrence_factorial f k hk S)
        (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- Sum the actual, label-dependent spatial contractions over every child
order. The branching factorial in their definition pays those orders.
Neither equality between different ordered contractions nor symmetry of
their Gram vectors is required.
-/
theorem shortMemorySpatialContraction_child_order_bound
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ}
    (edge : Equiv.Perm (Fin n) → Fin n → X → X → ℂ)
    (left right : Equiv.Perm (Fin n) → X → (Fin n → X) → Fin m → H)
    (child : Equiv.Perm (Fin n) → Fin n → X → ℂ)
    (root : X) (B a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hedge : ∀ σ i, ∑ y, ‖edge σ i root y‖ ≤ B i)
    (hchild : ∀ σ i y, ‖child σ i y‖ ≤ a i)
    (hl : ∀ σ y i, ‖left σ root y i‖ ≤ 1)
    (hr : ∀ σ y i, ‖right σ root y i‖ ≤ 1) :
    (∑ σ : Equiv.Perm (Fin n),
      ‖shortMemorySpatialContraction (edge σ) (left σ) (right σ) (child σ) root‖) ≤
        ∏ i, B i * a i := by
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n),
        (Nat.factorial n : ℝ)⁻¹ * ∏ i, B i * a i := by
      apply Finset.sum_le_sum
      intro σ _
      exact shortMemorySpatialContraction_bound (edge σ) (left σ) (right σ)
        (child σ) root B a ha (hedge σ) (hchild σ) (hl σ) (hr σ)
    _ = _ := by
      rw [← Finset.sum_mul, shortMemory_child_order_factorial, one_mul]

end TiltedIsing.Impl.RG
