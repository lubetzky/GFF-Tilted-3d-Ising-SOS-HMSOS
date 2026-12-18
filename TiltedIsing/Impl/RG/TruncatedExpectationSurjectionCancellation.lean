-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationSurjectionRecurrence
import Mathlib.Tactic

/-! # The ordered-partition logarithmic cancellation

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The alternating logarithmic weights of all surjections
sum to zero on every vertex carrier with at least two elements. The proof
uses the proved one-vertex recurrence and a finite telescoping identity.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem gaussian_alternating_telescope (a : ℕ → ℂ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * (a (r + 1) + a r)) =
      (-1 : ℂ) ^ n * a (n + 1) + a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Logarithmic weights cancel on two or more independent components.
The carrier counts actual surjections, so this is the finite combinatorial
cancellation needed for the moment–cumulant selection of connected forests. -/
theorem gaussianSurjection_logarithmic_cancellation {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
        (gaussianSurjectionCount (n + 1) (r + 1) : ℂ)) = 0 := by
  have hterm (r : ℕ) :
      ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
        (gaussianSurjectionCount (n + 1) (r + 1) : ℂ) =
      (-1 : ℂ) ^ r * ((gaussianSurjectionCount n (r + 1) : ℂ) +
        (gaussianSurjectionCount n r : ℂ)) := by
    rw [gaussianSurjectionCount_succ]
    push_cast
    have hr : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
    field_simp
  simp_rw [hterm]
  rw [gaussian_alternating_telescope (fun r => (gaussianSurjectionCount n r : ℂ)) n]
  rw [gaussianSurjectionCount_eq_zero_of_lt (Nat.lt_succ_self n),
    gaussianSurjectionCount_zero_right hn]
  simp

/-- Extending the range beyond the number of vertices adds only zero
terms, since there are no surjections onto more nonempty blocks. -/
theorem gaussianSurjection_logarithmic_sum_extend {n N : ℕ} (h : n ≤ N) :
    (∑ r ∈ Finset.range N, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
      (gaussianSurjectionCount n (r + 1) : ℂ)) =
    ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
      (gaussianSurjectionCount n (r + 1) : ℂ) := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro r _ hr
  have hnr : n < r + 1 := by simp only [Finset.mem_range, not_lt] at hr; omega
  rw [gaussianSurjectionCount_eq_zero_of_lt hnr]
  simp

end TiltedIsing.Impl.RG
