-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Distinct occurrence assignments and degree reserves

An assignment at a vertex is an injection from its incident tree lines
to its contracted occurrences. Occurrences remain distinct even when
their positions or labels agree. This module does not replace the
spanning-tree carrier by degree sequences.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Assign every incident line to a distinct contracted occurrence.
`d i` is the number of incident lines at vertex `i`;
`c i` is its contracted capacity. This is the actual type of independent
injections, with no quotient by labels or positions. -/
abbrev JetKernelOneStepAssignments {s : ℕ} (c d : Fin s → ℕ) :=
  (i : Fin s) → (Fin (d i) ↪ Fin (c i))

/-- The exact count of independent occurrence assignments is a product
of falling factorials. No capacity assumption is needed: an impossible
injection contributes zero. -/
theorem jetKernelOneStepAssignments_card {s : ℕ} (c d : Fin s → ℕ) :
    Fintype.card (JetKernelOneStepAssignments c d) =
      ∏ i, (c i).descFactorial (d i) := by
  simp [JetKernelOneStepAssignments, Fintype.card_pi]

/-- When capacity suffices the falling factorial is the factorial ratio. The capacity premise is essential for natural division. -/
theorem jetKernelOneStep_assignment_factorial_ratio (c d : ℕ) (h : d ≤ c) :
    c.descFactorial d = c.factorial / (c - d).factorial := by
  exact Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero _) (Nat.factorial_mul_descFactorial h)

/-- Cancellation against the degree factorial leaves one binomial
coefficient. Writing the degree as `k + 1` keeps this identity valid
also when `k + 1 > c`. -/
theorem jetKernelOneStep_assignment_degree_cancel (c k : ℕ) :
    c.descFactorial (k + 1) = k.factorial * (c * (c - 1).choose k) := by
  cases c with
  | zero => simp
  | succ c =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.add_sub_cancel]
    ring

/-- Summing the cancelled assignments over every positive degree gives
exactly `c * 2^(c-1)`. Zero capacity has no positive-degree assignment. -/
theorem jetKernelOneStep_assignment_degree_sum (c : ℕ) :
    (∑ k ∈ Finset.range c, c * (c - 1).choose k) = c * 2 ^ (c - 1) := by
  cases c with
  | zero => simp
  | succ c =>
    rw [← Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    rw [Nat.sum_range_choose]

/-- The remaining occurrence factor is bounded by the degree reserve
`4^c / 2`, written without division. -/
theorem jetKernelOneStep_assignment_four_reserve (c : ℕ) :
    2 * (c * 2 ^ (c - 1)) ≤ 4 ^ c := by
  cases c with
  | zero => simp
  | succ c =>
    have hc : c + 1 ≤ 2 ^ (c + 1) := (Nat.lt_two_pow_self (n := c + 1)).le
    calc
      2 * ((c + 1) * 2 ^ (c + 1 - 1)) = (c + 1) * 2 ^ (c + 1) := by
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
      _ ≤ 2 ^ (c + 1) * 2 ^ (c + 1) := Nat.mul_le_mul_right _ hc
      _ = 4 ^ (c + 1) := by rw [← mul_pow]; norm_num

/-- Multiplying the exact degree cancellations across vertices retains
the factorials which cancel the degree-refined tree count. -/
theorem jetKernelOneStep_assignment_product_cancel {s : ℕ} (c k : Fin s → ℕ) :
    (∏ i, (c i).descFactorial (k i + 1)) =
      (∏ i, (k i).factorial) * ∏ i, c i * (c i - 1).choose (k i) := by
  simp_rw [jetKernelOneStep_assignment_degree_cancel]
  exact Finset.prod_mul_distrib

/-- The unrestricted degree sum factors exactly into the local reserves.
The tree-degree constraint may subsequently be imposed by taking a
subsum, since every summand is nonnegative. -/
theorem jetKernelOneStep_assignment_degree_product_sum {s : ℕ} (c : Fin s → ℕ) :
    (∑ k ∈ Fintype.piFinset (fun i => Finset.range (c i)),
      ∏ i, c i * (c i - 1).choose (k i)) = ∏ i, c i * 2 ^ (c i - 1) := by
  rw [← Finset.prod_univ_sum (fun i : Fin s => Finset.range (c i))
    (fun i k => c i * (c i - 1).choose k)]
  simp_rw [jetKernelOneStep_assignment_degree_sum]

/-- A degree-constrained subsum is bounded by the unrestricted product.
`D` is any collection of excess-degree vectors inside
the contracted capacities; in the application it also imposes
`sum k = s-2`. The conclusion is the reserve remaining after the
degree factorials have cancelled. No tree enumeration is assumed here. -/
theorem jetKernelOneStep_assignment_degree_subsum {s : ℕ} (c : Fin s → ℕ)
    (D : Finset (Fin s → ℕ))
    (hD : D ⊆ Fintype.piFinset (fun i => Finset.range (c i))) :
    (∑ k ∈ D, ∏ i, c i * (c i - 1).choose (k i)) ≤
      ∏ i, c i * 2 ^ (c i - 1) := by
  rw [← jetKernelOneStep_assignment_degree_product_sum]
  exact Finset.sum_le_sum_of_subset hD

/-- The global power-of-four reserve includes precisely one factor two
per vertex, with no division or positivity side conditions. -/
theorem jetKernelOneStep_assignment_product_four_reserve {s : ℕ} (c : Fin s → ℕ) :
    2 ^ s * (∏ i, c i * 2 ^ (c i - 1)) ≤ ∏ i, 4 ^ (c i) := by
  calc
    _ = ∏ i, 2 * (c i * 2 ^ (c i - 1)) := by
      simp only [Finset.prod_mul_distrib, Fin.prod_const]
    _ ≤ _ := Finset.prod_le_prod fun i _ => jetKernelOneStep_assignment_four_reserve (c i)

end TiltedIsing.Impl.RG
