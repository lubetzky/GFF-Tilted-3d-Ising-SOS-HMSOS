-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1AnalyticLogBridge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open scoped BigOperators

/-- The normalized coupling derivative reads one coefficient of a finite polynomial. -/
theorem packet8UV_finitePolynomial_taylorCoeff (b : ℕ → ℂ) (M r : ℕ) :
    (r.factorial : ℂ)⁻¹ * iteratedDeriv r
      (fun u : ℂ => ∑ k ∈ Finset.range M, u ^ k * b k) 0 =
      if r < M then b r else 0 := by
  classical
  have hdiff (k : ℕ) (hk : k ∈ Finset.range M) :
      ContDiffAt ℂ r (fun u : ℂ => u ^ k * b k) 0 :=
    (contDiffAt_id.pow k).mul contDiffAt_const
  rw [iteratedDeriv_fun_sum hdiff]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  by_cases hr : r < M
  · rw [Finset.sum_eq_single r]
    · simp [hr, Nat.factorial_ne_zero]
    · intro k hk hkr
      simp [Ne.symm hkr]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hr))
  · have hne : ∀ k ∈ Finset.range M, k ≠ r := by
      intro k hk
      exact ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) (le_of_not_gt hr))
    have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
        (if r = k then (k.factorial : ℂ) * b k else 0) = 0 := by
      simp [Ne.symm (hne k hk)]
    simp [Finset.sum_eq_zero hterm, hr]

end TiltedIsing.Impl.RG.Weak51

end
