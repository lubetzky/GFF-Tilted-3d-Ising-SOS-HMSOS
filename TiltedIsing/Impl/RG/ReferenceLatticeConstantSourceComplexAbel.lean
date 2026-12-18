-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceProductAssembly
import Mathlib.Tactic

/-! # Complex summation by parts for radial traces -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A nonnegative decreasing weight preserves a bound on the complex partial sums. -/
theorem referenceLattice_complex_abel_weighted_sum_bound
    (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (ha : ∀ j ≤ n, ‖∑ i ∈ Finset.range j, a i‖ ≤ C) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * a i‖ ≤ C * w 0 := by
  cases n with
  | zero => simpa using mul_nonneg hC (hw0 0)
  | succ n =>
    have hab := Finset.sum_range_by_parts (fun i => (w i : ℂ)) a (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hab
    rw [hab]
    calc
      _ ≤ ‖(w n : ℂ) * ∑ i ∈ Finset.range (n + 1), a i‖ +
          ‖∑ i ∈ Finset.range n, ((w (i + 1) : ℂ) - w i) *
            ∑ j ∈ Finset.range (i + 1), a j‖ := norm_sub_le _ _
      _ ≤ w n * C + ∑ i ∈ Finset.range n, (w i - w (i + 1)) * C := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 n)]
          exact mul_le_mul_of_nonneg_left (ha (n + 1) le_rfl) (hw0 n)
        · apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          have hd : w (i + 1) - w i ≤ 0 := sub_nonpos.mpr (hw (Nat.le_succ i))
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos hd]
          have hn : 0 ≤ -(w (i + 1) - w i) := neg_nonneg.mpr hd
          simpa only [neg_sub] using
            mul_le_mul_of_nonneg_left (ha (i + 1) (by omega)) hn
      _ = C * w 0 := by
        have ht : ∀ m, (∑ i ∈ Finset.range m, (w i - w (i + 1))) = w 0 - w m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [← Finset.sum_mul, ht n]
        ring

/-- A weighted consecutive tail is bounded by twice the uniform prefix bound. -/
theorem referenceLattice_complex_abel_weighted_tail_bound
    (a : ℕ → ℂ) (w : ℕ → ℝ) (m n : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (ha : ∀ j ≤ m + n, ‖∑ i ∈ Finset.range j, a i‖ ≤ C) :
    ‖∑ i ∈ Finset.range n, (w (m + i) : ℂ) * a (m + i)‖ ≤ 2 * C * w m := by
  apply referenceLattice_complex_abel_weighted_sum_bound (fun i => a (m + i))
    (fun i => w (m + i)) n (2 * C) (by positivity)
    (fun i j hij => hw (Nat.add_le_add_left hij m)) (fun i => hw0 (m + i))
  intro j hj
  have heq : (∑ i ∈ Finset.range j, a (m + i)) =
      (∑ i ∈ Finset.range (m + j), a i) - ∑ i ∈ Finset.range m, a i := by
    rw [Finset.sum_range_add]
    ring
  rw [heq]
  have h1 := ha (m + j) (by omega)
  have h2 := ha m (by omega)
  have h := norm_sub_le (∑ i ∈ Finset.range (m + j), a i)
    (∑ i ∈ Finset.range m, a i)
  linarith

end TiltedIsing.Impl.RG
