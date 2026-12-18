-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryDegreeSum
import Mathlib.Tactic

/-! # Uniform internal short-memory sums

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are internal combinatorial estimates, not the
renormalized determinant-tree theorem of GMT20. Child permutation labels
are canceled by their exponential-series factorial; branching skeletons,
field degrees and polynomial path marks have cutoff-independent bounds.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A branching vertex's exponential-series factorial pays all orders
of its distinct children. This includes a vertex with no children.
-/
theorem shortMemory_child_order_factorial (s : ℕ) :
    (∑ _σ : Equiv.Perm (Fin s), (Nat.factorial s : ℝ)⁻¹) = 1 := by
  simp [Fintype.card_perm, Nat.factorial_ne_zero]

/-- The same factorial cancellation holds simultaneously at all branching
vertices, before any restriction to a subset of allowed labels.
-/
theorem shortMemory_all_child_orders_factorial {V : Type*} [Fintype V]
    (children : V → ℕ) :
    (∑ _σ : (v : V) → Equiv.Perm (Fin (children v)),
      ∏ v, (Nat.factorial (children v) : ℝ)⁻¹) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  simp [Nat.factorial_ne_zero]

/-- Any restriction on the actual child-order labels has total normalized
weight at most one, independently of the number of vertices or degrees.
-/
theorem shortMemory_restricted_child_orders_factorial {V : Type*} [Fintype V]
    (children : V → ℕ)
    (S : Finset ((v : V) → Equiv.Perm (Fin (children v)))) :
    (∑ _σ ∈ S, ∏ v, (Nat.factorial (children v) : ℝ)⁻¹) ≤ 1 := by
  rw [← shortMemory_all_child_orders_factorial children]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
  intro _ _ _
  positivity

/-- Degree/branching sums and polynomial choices of path marks have a
joint, cutoff-independent short-memory bound. The summand uses the actual
endpoint count of each skeleton. This is a numerical majorant theorem;
no conclusion about an RG amplitude is built into its definition.
-/
theorem shortMemory_branching_degree_mark_cutoff_bound
    (r t : ℕ) (D ε : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hsmall : 4 * Real.sqrt (D ^ 2 * ε) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (d : ℕ),
      (((d : ℝ) + 1) ^ t *
        (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ)))) *
        (∑ n ∈ A, ((n : ℝ) + 1) ^ r * D ^ n *
          ∑ T ∈ shortMemorySkeletons n, ε ^ shortMemorySkeletonEndpoints T) ≤
      C * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) := by
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ r * D ^ n *
    ∑ T ∈ shortMemorySkeletons n, ε ^ shortMemorySkeletonEndpoints T
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    dsimp [a]
    have hD₀ : 0 ≤ D := by linarith
    positivity
  have hs : Summable a :=
    shortMemory_branching_with_degree_reserve_summable r D ε hD hε hsmall
  obtain ⟨K, hK, hb⟩ := shortMemory_polynomial_mark_bound t
  let B := 1 + ∑' n, a n
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨K * B, mul_pos hK hB, ?_⟩
  intro A d
  have hA : ∑ n ∈ A, a n ≤ B :=
    (hs.sum_le_tsum A (fun n _ => ha n)).trans (by dsimp [B]; linarith)
  calc
    _ ≤ (K * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ)))) * B := by
      apply mul_le_mul (hb d) hA
      · exact Finset.sum_nonneg (fun n _ => ha n)
      · positivity
    _ = _ := by ring

end TiltedIsing.Impl.RG
