-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Field-selection normalization and the complete numerical reserve
 The binomial factors count
subsets of distinct input occurrences. Branching normalization is `1/s!`.
These are scalar consequences of the actual tree-and-assignment count;
they do not assume a bound on a contracted kernel.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Choose exactly the retained occurrences at every input vertex. -/
abbrev JetKernelOneStepSelections {s : ℕ} (f e : Fin s → ℕ) :=
  (i : Fin s) → {S : Finset (Fin (f i)) // S.card = e i}

/-- Field selections have precisely the binomial multiplicity. Repeated physical labels do not identify occurrence subsets. -/
theorem jetKernelOneStepSelections_card {s : ℕ} (f e : Fin s → ℕ) :
    Fintype.card (JetKernelOneStepSelections f e) = ∏ i, (f i).choose (e i) := by
  simp [JetKernelOneStepSelections, Fintype.card_pi]

/-- Splitting one normalized input into retained and contracted fields
has the canonical factorial coefficient, including both factorials. -/
theorem jetKernelOneStep_selection_factorials (f e : ℕ) (he : e ≤ f) :
    (f.choose e : ℝ) / (f.factorial : ℝ) =
      1 / ((e.factorial : ℝ) * ((f - e).factorial : ℝ)) := by
  have h : (f.choose e : ℝ) * (e.factorial : ℝ) * ((f - e).factorial : ℝ) =
      (f.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial he
  field_simp
  nlinarith [h]

/-- Cancellation of the tree factorial against the cumulant symmetry
factor leaves exactly `1/(s(s-1))`. -/
theorem jetKernelOneStep_branching_factorials (s : ℕ) (hs : 2 ≤ s) :
    ((s - 2).factorial : ℝ) / (s.factorial : ℝ) =
      1 / ((s : ℝ) * (s - 1 : ℕ)) := by
  have hs1 : s - 1 + 1 = s := by omega
  have hs2 : s - 2 + 1 = s - 1 := by omega
  have h1 : (s - 1).factorial = (s - 1) * (s - 2).factorial := by
    conv_lhs => rw [← hs2, Nat.factorial_succ]
    rw [hs2]
  have h2 : s.factorial = s * (s - 1).factorial := by
    conv_lhs => rw [← hs1, Nat.factorial_succ]
    rw [hs1]
  have hfac : (s.factorial : ℝ) = (s : ℝ) * (s - 1 : ℕ) *
      ((s - 2).factorial : ℝ) := by
    rw [h2, h1]
    push_cast
    ring
  rw [hfac]
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hs10 : ((s - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : s - 1 ≠ 0)
  field_simp

/-- The actual tree/assignment count in real scalar units. -/
theorem jetKernelOneStep_assignment_real_bound {s : ℕ} (c : Fin s → ℕ) (hs : 2 ≤ s) :
    (Nat.card (JetKernelOneStepAssignedWickTrees c) : ℝ) ≤
      ((s - 2).factorial : ℝ) / 2 ^ s * ∏ i, (4 : ℝ) ^ (c i) := by
  have h : (2 : ℝ) ^ s * Nat.card (JetKernelOneStepAssignedWickTrees c) ≤
      ((s - 2).factorial : ℝ) * ∏ i, (4 : ℝ) ^ (c i) := by
    exact_mod_cast jetKernelOneStep_wickTree_assignments_four_reserve c hs
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)).mpr
  convert h using 1 <;> ring

/-- Simultaneous binomial summation of the actual tree-and-assignment
multiplicities, with no degree or spatial-range dependent loss.

`f` are complete input degrees; `a` is the cost of one
retained field and `τ` the contracted cost. `hreserve` is exactly the
standing degree reserve. The sum includes every external selection,
every labelled Wick tree and every incident-field assignment. -/
theorem jetKernelOneStep_counted_degree_reserve {s : ℕ}
    (f : Fin s → ℕ) (hs : 2 ≤ s) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hreserve : a + 4 * τ ≤ 1) :
    (∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) ≤
      ((s - 2).factorial : ℝ) / 2 ^ s := by
  have hp (e : Fin s → ℕ) : 0 ≤ ∏ i,
      ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i) := by positivity
  calc
    _ ≤ ∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
        (((s - 2).factorial : ℝ) / 2 ^ s) *
          ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * (4 * τ) ^ (f i - e i) := by
      apply Finset.sum_le_sum
      intro e _
      apply (mul_le_mul_of_nonneg_right
        (jetKernelOneStep_assignment_real_bound (fun i => f i - e i) hs) (hp e)).trans_eq
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    _ = (((s - 2).factorial : ℝ) / 2 ^ s) * ∏ i,
        (∑ e ∈ Finset.range (f i + 1), ((f i).choose e : ℝ) *
          a ^ e * (4 * τ) ^ (f i - e)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.prod_univ_sum (fun i => Finset.range (f i + 1))
        (fun i e => ((f i).choose e : ℝ) * a ^ e * (4 * τ) ^ (f i - e))).symm
    _ ≤ (((s - 2).factorial : ℝ) / 2 ^ s) * ∏ _i : Fin s, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun e _ => by positivity)
      · intro i _
        exact jetKernelOneStep_binomial_reserve (f i) a τ ha hτ hreserve
    _ = _ := by simp

/-- The complete numerical constant of the branching part.
The factor four is the change of scale in the dimensionless norm.
This is a scalar counting theorem; identifying the weighted kernel
norm with its spatial/determinant majorant is a separate obligation. -/
theorem jetKernelOneStep_counted_branching_reserve {s : ℕ}
    (f : Fin s → ℕ) (hs : 2 ≤ s) (a τ lam : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hreserve : a + 4 * τ ≤ 1) :
    (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
      (∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
          ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) ≤
      4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s := by
  apply (mul_le_mul_of_nonneg_left
    (jetKernelOneStep_counted_degree_reserve f hs a τ ha hτ hreserve) (by positivity)).trans_eq
  have hf := jetKernelOneStep_branching_factorials s hs
  rw [div_pow]
  simp only [one_pow]
  calc
    _ = (4 * lam ^ (s - 1)) *
        (((s - 2).factorial : ℝ) / (s.factorial : ℝ)) / 2 ^ s := by ring
    _ = _ := by rw [hf]; ring

end TiltedIsing.Impl.RG
