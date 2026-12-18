-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesExternalMomentPolynomial
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # All-order formal logarithm with actual external Grassmann coefficients

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Activity exponents live in their additive monoid
algebra; the coefficient ring remains the actual exterior algebra.
The log is computed from normalized moments, independently of cumulants.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The logarithmic Taylor polynomial of the normalized moment polynomial
with all external coefficients retained in their original order. -/
noncomputable def firstSourceExternalLogMomentPolynomial {V A : Type*}
    [Fintype V] [Ring A] [Algebra ℂ A] (moment : Finset V → A) :
    AddMonoidAlgebra A (V →₀ ℕ) :=
  ∑ r ∈ (Finset.range (Fintype.card V+1)).erase 0,
    (((-1 : ℂ)^(r-1))/(r : ℂ)) • (firstSourceExternalMomentPolynomial moment-1)^r

/-- Removing the normalized empty moment from the full external-valued
moment polynomial is exactly subtraction of the multiplicative unit. -/
theorem firstSourceExternalMomentPolynomial_sub_one {V A : Type*}
    [Fintype V] [Ring A] (moment : Finset V → A) (hm : moment ∅ = 1) :
    firstSourceExternalMomentPolynomial moment-1 =
      firstSourceExternalMomentPolynomial (fun S => if S = ∅ then 0 else moment S) := by
  classical
  apply sub_eq_iff_eq_add.mpr
  unfold firstSourceExternalMomentPolynomial
  have h (S : Finset V) : AddMonoidAlgebra.single (firstSourceLabelDegree S) (moment S) =
      (AddMonoidAlgebra.single (firstSourceLabelDegree S) (if S = ∅ then 0 else moment S) :
        AddMonoidAlgebra A (V →₀ ℕ)) + if S = ∅ then 1 else 0 := by
    by_cases he : S = ∅
    · subst S
      simp [hm,firstSourceLabelDegree,AddMonoidAlgebra.one_def]
    · simp [he]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

/-- The full external-valued squarefree coefficient of the logarithm is
the ordered nonempty partition expression, with no scalar projection. -/
theorem firstSourceExternalLogMomentPolynomial_coefficient {V A : Type*}
    [Fintype V] [Ring A] [Algebra ℂ A] (moment : Finset V → A) (hm : moment ∅ = 1) :
    (firstSourceExternalLogMomentPolynomial moment).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ∑ r ∈ (Finset.range (Fintype.card V+1)).erase 0,
        (((-1 : ℂ)^(r-1))/(r : ℂ)) •
          ∑ f : V → Fin r, if Function.Surjective f then
            (List.ofFn fun j => moment (firstSourceLabelFibers f j)).prod else 0 := by
  classical
  unfold firstSourceExternalLogMomentPolynomial
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
  rw [firstSourceExternalMomentPolynomial_sub_one moment hm,
    firstSourceExternalMomentPolynomial_pow_coefficient_surjective _ (by simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hs : Function.Surjective f
  · simp only [hs,ite_true]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    have he : firstSourceLabelFibers f j ≠ ∅ := by
      obtain ⟨v,hv⟩ := hs j
      exact Finset.ne_empty_of_mem (show v ∈ firstSourceLabelFibers f j by
        simp [firstSourceLabelFibers,hv])
    simp only [he,ite_false]
  · simp only [hs,ite_false]

/-- The actual coefficient-valued Gaussian cumulant is the full
squarefree coefficient of the logarithm of its normalized Berezin
moment polynomial. This holds even for singular physical covariance. -/
theorem firstSourceGaussianExternalLog_coefficient {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) :
    (firstSourceExternalLogMomentPolynomial (fun S =>
      externalCovarianceFunctional C (((S : Finset V).sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      gaussianCovarianceJointCumulant C X := by
  rw [firstSourceExternalLogMomentPolynomial_coefficient _ (by
    simp [← externalCovarianceFunctional_doubled])]
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  refine Finset.sum_congr rfl ?_
  intro r hr
  congr 1
  refine Finset.sum_congr (by ext f; simp) ?_
  intro f hf
  by_cases hs : Function.Surjective f
  · simp only [hs,ite_true]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    have he : firstSourceLabelFibers f j = Finset.univ.filter (fun i => f i = j) := by
      ext v
      simp [firstSourceLabelFibers]
    rw [he]
  · simp only [hs,ite_false]

end TiltedIsing.Impl.RG
