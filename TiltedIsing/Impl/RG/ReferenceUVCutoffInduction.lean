-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Closing the cutoff comparison recurrence

Index the comparison by the number of shells integrated
below the smaller upper cutoff. The scalar increment sum has ratio
(1/4) when written as a recurrence in that index.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The numerical induction. The sequences give the
irrelevant and dangerous parts of the cutoff difference, and `A`
represents the scalar increment memory. This lemma closes the
induction from the one-step difference bound and the dangerous-sector bound. -/
theorem referenceUV_cutoff_decay_of_recurrences
    (N : ℕ) (M a u : ℝ) (I D A : ℕ → ℝ)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hu : u ≤ (3 / 4 : ℝ) ^ N)
    (hsmall : a * (1 + (35 / 16) * M) ≤ M / 16)
    (hinit : I 0 + D 0 ≤ M) (hA : A 0 = 0)
    (hmem : ∀ k < N, A (k + 1) = I k + D k + A k / 4)
    (hirr : ∀ k < N, I (k + 1) ≤ (11 / 16) * (I k + D k))
    (hdang : ∀ k < N, D (k + 1) ≤ a * (I (k + 1) + u + A (k + 1))) :
    ∀ k ≤ N, I k + D k ≤ M * (3 / 4 : ℝ) ^ k := by
  suffices h : ∀ k ≤ N, I k + D k ≤ M * (3 / 4 : ℝ) ^ k ∧
      A k ≤ 2 * M * (3 / 4 : ℝ) ^ k from fun k hk => (h k hk).1
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, mul_one, hA]
    exact ⟨hinit, by linarith⟩
  | succ k ih =>
    intro hk
    have hk' := Nat.lt_of_succ_le hk
    obtain ⟨hprev, hprevA⟩ := ih hk'.le
    have hpow : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    have hu' : u ≤ (3 / 4 : ℝ) ^ k :=
      hu.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'.le)
    have hnextA : A (k + 1) ≤ (3 / 2) * M * (3 / 4 : ℝ) ^ k := by
      rw [hmem k hk']
      linarith
    have hnextI : I (k + 1) ≤ (11 / 16) * M * (3 / 4 : ℝ) ^ k := by
      calc
        _ ≤ (11 / 16) * (I k + D k) := hirr k hk'
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprev (by norm_num)
    have hnextD : D (k + 1) ≤ (M / 16) * (3 / 4 : ℝ) ^ k := by
      calc
        _ ≤ a * (I (k + 1) + u + A (k + 1)) := hdang k hk'
        _ ≤ a * ((1 + (35 / 16) * M) * (3 / 4 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ ha
          linarith only [hnextI, hu', hnextA,
            show (1 + (35 / 16) * M) * (3 / 4 : ℝ) ^ k =
              (3 / 4 : ℝ) ^ k + (35 / 16) * M * (3 / 4 : ℝ) ^ k by ring]
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hpow
    rw [pow_succ]
    constructor <;> linarith only [hnextI, hnextD, hnextA,
      show M * ((3 / 4 : ℝ) ^ k * (3 / 4)) = (3 / 4) * M * (3 / 4 : ℝ) ^ k by ring,
      show 2 * M * ((3 / 4 : ℝ) ^ k * (3 / 4)) = (3 / 2) * M * (3 / 4 : ℝ) ^ k by ring]

/-- Scalar increment summation at the matching scale. A source degree
of at least three contributes a factor at most one half per scale.
This is the quantitative convolution with the cutoff comparison rate
in the last part. -/
theorem referenceUV_scalar_cutoff_memory_bound (N : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1/2) :
    (∑ j ∈ Finset.range N, b^(j+1) * (3/4 : ℝ)^(N-j-1)) ≤
      2*(3/4 : ℝ)^N := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, (1/2 : ℝ)^(j+1) * (3/4 : ℝ)^(N-j-1) := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
    _ = 2*((3/4 : ℝ)^N - (1/2 : ℝ)^N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have he : (∑ j ∈ Finset.range N, (1/2 : ℝ)^(j+1) * (3/4 : ℝ)^(N+1-j-1)) =
            (3/4 : ℝ) * ∑ j ∈ Finset.range N, (1/2 : ℝ)^(j+1) * (3/4 : ℝ)^(N-j-1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [show N+1-j-1 = (N-j-1)+1 by have := Finset.mem_range.mp hj; omega, pow_succ]
          ring
        rw [he, ih, show N+1-N-1 = 0 by omega, pow_zero, mul_one]
        rw [pow_succ (3/4 : ℝ), pow_succ (1/2 : ℝ)]
        ring
    _ ≤ _ := by
      have hh : 0 ≤ (1/2 : ℝ)^N := by positivity
      linarith

end TiltedIsing.Impl.RG
