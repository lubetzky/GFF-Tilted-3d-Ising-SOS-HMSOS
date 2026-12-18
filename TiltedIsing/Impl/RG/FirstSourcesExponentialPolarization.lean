-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSquarefreeConvolution
import Mathlib.Tactic

/-! # Polarization into labelled exponential coefficients

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Passing between univariate exponential coefficients and
distinct original labels multiplies order n by n!. Subset convolution
proves compatibility with ordered powers, even in a noncommutative
coefficient algebra.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

@[simp] theorem firstSourceLabelDegree_eq_zero {V : Type*} (S : Finset V) :
    firstSourceLabelDegree S = 0 ↔ S = ∅ := by
  classical
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have he := congrArg (fun d : V →₀ ℕ => d v) h
    simp [hv] at he
  · rintro rfl
    simp [firstSourceLabelDegree]

/-- Factorial polarization of a univariate coefficient sequence. It
retains precisely its squarefree activity coefficients. -/
noncomputable def firstSourceExponentialPolarization {V B : Type*}
    [Fintype V] [Ring B] [Algebra ℂ B] (f : PowerSeries B) :
    AddMonoidAlgebra B (V →₀ ℕ) :=
  firstSourceExternalMomentPolynomial (fun S => (S.card.factorial : ℂ) • PowerSeries.coeff S.card f)

/-- The binomial label multiplicity cancels the two block factorials,
so polarization intertwines ordered powers at every squarefree support. -/
theorem firstSourceExponentialPolarization_pow_coefficient {V B : Type*}
    [Fintype V] [Ring B] [Algebra ℂ B] (f : PowerSeries B) (r : ℕ) (S : Finset V) :
    (firstSourceExponentialPolarization (V := V) f ^ r).coeff (firstSourceLabelDegree S) =
      (S.card.factorial : ℂ) • PowerSeries.coeff S.card (f^r) := by
  classical
  induction r generalizing S with
  | zero =>
    simp only [pow_zero,AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single_apply,
      PowerSeries.coeff_one]
    by_cases hS : S = ∅
    · subst S
      simp [firstSourceLabelDegree]
    · have hz : (0 : V →₀ ℕ) ≠ firstSourceLabelDegree S := by
        intro h
        exact hS ((firstSourceLabelDegree_eq_zero S).mp h.symm)
      simp [hz,hS]
  | succ r ih =>
    rw [pow_succ']
    change (firstSourceExternalMomentPolynomial (fun T : Finset V =>
      (T.card.factorial : ℂ) • PowerSeries.coeff T.card f) *
      firstSourceExponentialPolarization f ^ r).coeff _ = _
    rw [firstSourceMomentPolynomial_mul_coefficient]
    simp_rw [ih,smul_mul_assoc,mul_smul_comm]
    rw [firstSource_subset_card_convolution S (fun k l => (k.factorial : ℂ) •
      (l.factorial : ℂ) • (PowerSeries.coeff k f * PowerSeries.coeff l (f^r)))]
    calc
      _ = ∑ k ∈ Finset.range (S.card+1), (S.card.factorial : ℂ) •
          (PowerSeries.coeff k f * PowerSeries.coeff (S.card-k) (f^r)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact firstSource_choose_factorial_smul S.card k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
      _ = _ := by
        rw [← Finset.smul_sum,pow_succ',PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end TiltedIsing.Impl.RG
