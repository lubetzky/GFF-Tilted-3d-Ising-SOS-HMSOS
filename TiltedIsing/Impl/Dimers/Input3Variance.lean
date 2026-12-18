-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Step4

import Mathlib.Tactic

/-!
# Step (5), finite part: the variance inequality

Let `P` and `Q` be probability mass functions on a finite set with `P ≤ 3 Q`, and let
`f₀, …, f_{m-1}` be real functions with the same `P`-mean `p`. Then for every real `ℓ`
\[
 (p - \ell)^2 \le E_P (A - \ell)^2 \le 3 E_Q (A - \ell)^2 ,\qquad A = \frac1m \sum_j f_j,
\]
and the right-hand side is expanded in the second moments `E_Q (f_j f_{j'})` and the first moments
`E_Q f_j`. This is the second display of step (5): the
first inequality is Cauchy–Schwarz for the probability `P` (the mean of `A` under `P` is `p`), the
second is `P ≤ 3 Q` applied to the nonnegative function `(A - ℓ)^2`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators

/-- **Variance inequality (finite form).** -/
theorem sq_sub_le_three_mul_variance {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hP1 : ∑ ω, P ω = 1) (hP0 : ∀ ω, 0 ≤ P ω) (hQ1 : ∑ ω, Q ω = 1)
    (hPQ : ∀ ω, P ω ≤ 3 * Q ω) {m : ℕ} (hm : 0 < m) (f : Fin m → Ω → ℝ) (p ℓ : ℝ)
    (hp : ∀ j, ∑ ω, P ω * f j ω = p) :
    (p - ℓ) ^ 2 ≤ 3 * ((1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', ∑ ω, Q ω * (f j ω * f j' ω) -
      (2 * ℓ / m) * ∑ j, ∑ ω, Q ω * f j ω + ℓ ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set A : Ω → ℝ := fun ω => (1 / (m : ℝ)) * ∑ j, f j ω with hA
  have hEA : ∑ ω, P ω * A ω = p := by
    calc ∑ ω, P ω * A ω = (1 / (m : ℝ)) * ∑ j, ∑ ω, P ω * f j ω := by
          simp only [hA, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = p := by
          rw [Finset.sum_congr rfl fun j _ => hp j]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  -- Cauchy–Schwarz for `P`
  have hCS : (p - ℓ) ^ 2 ≤ ∑ ω, P ω * (A ω - ℓ) ^ 2 := by
    have h0 : 0 ≤ ∑ ω, P ω * ((A ω - ℓ) - (p - ℓ)) ^ 2 :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hP0 ω) (sq_nonneg _)
    have e : ∑ ω, P ω * ((A ω - ℓ) - (p - ℓ)) ^ 2 =
        ∑ ω, P ω * (A ω - ℓ) ^ 2 - 2 * (p - ℓ) * ∑ ω, P ω * (A ω - ℓ) +
          (p - ℓ) ^ 2 * ∑ ω, P ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have hm1 : ∑ ω, P ω * (A ω - ℓ) = p - ℓ := by
      simp only [mul_sub, Finset.sum_sub_distrib, hEA, ← Finset.sum_mul, hP1, one_mul]
    rw [e, hm1, hP1] at h0
    nlinarith
  -- comparison with `Q`
  have hcmp : ∑ ω, P ω * (A ω - ℓ) ^ 2 ≤ 3 * ∑ ω, Q ω * (A ω - ℓ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => by
      nlinarith [mul_le_mul_of_nonneg_right (hPQ ω) (sq_nonneg (A ω - ℓ))]
  -- expansion of the `Q`-variance
  have hexp : ∑ ω, Q ω * (A ω - ℓ) ^ 2 =
      (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', ∑ ω, Q ω * (f j ω * f j' ω) -
        (2 * ℓ / m) * ∑ j, ∑ ω, Q ω * f j ω + ℓ ^ 2 := by
    have h1 : ∑ ω, Q ω * (A ω - ℓ) ^ 2 =
        ∑ ω, Q ω * A ω ^ 2 - 2 * ℓ * ∑ ω, Q ω * A ω + ℓ ^ 2 * ∑ ω, Q ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have h2 : ∑ ω, Q ω * A ω ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', ∑ ω, Q ω * (f j ω * f j' ω) := by
      have hsq : ∀ ω, (∑ j, f j ω) ^ 2 = ∑ j, ∑ j', f j ω * f j' ω := fun ω => by
        rw [sq, Finset.sum_mul_sum]
      have : ∀ ω, Q ω * A ω ^ 2 =
          (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', Q ω * (f j ω * f j' ω) := by
        intro ω
        have e1 : A ω ^ 2 = (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', f j ω * f j' ω := by
          simp only [hA]
          rw [mul_pow, hsq ω, one_div_pow]
        rw [e1, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun ω _ => this ω, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have h3 : ∑ ω, Q ω * A ω = (1 / (m : ℝ)) * ∑ j, ∑ ω, Q ω * f j ω := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, h2, h3, hQ1]
    ring
  rw [← hexp]
  exact hCS.trans hcmp

end TiltedIsing.Impl.Dimers

end
