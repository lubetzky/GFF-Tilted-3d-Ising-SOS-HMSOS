-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
public import TiltedIsing.Impl.RG.ReferenceUVQuadraticScalarPairing
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Exact two-density cumulant at order zero in the coupling -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Dimers

private theorem two_surjective_labels (f : Fin 2 → Fin 2) :
    Function.Surjective f ↔ f = ![0,1] ∨ f = ![1,0] := by
  constructor
  · intro hf
    have hn : f 0 ≠ f 1 := by
      intro he
      have hi := (Finite.injective_iff_surjective.mpr hf)
      exact (by decide : (0 : Fin 2) ≠ 1) (hi he)
    have h0 : f 0 = 0 ∨ f 0 = 1 := by
      generalize h : f 0 = a
      fin_cases a <;> decide
    have h1 : f 1 = 0 ∨ f 1 = 1 := by
      generalize h : f 1 = a
      fin_cases a <;> decide
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hn (h0.trans h1.symm)).elim
    · left
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · right
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · exact (hn (h0.trans h1.symm)).elim
  · rintro (rfl | rfl) i
    · exact ⟨i, by fin_cases i <;> rfl⟩
    · fin_cases i
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩

private theorem two_blockMoment {n d : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : Fin 2 → GaussianExternalAlgebra n d) :
    gaussianJointMoment K hK X Finset.univ =
      externalGaussianExpectation K hK (X 0 * X 1) := by
  have hs : (Finset.univ : Finset (Fin 2)).sort (· ≤ ·) = [0,1] := by
    rw [Fin.sort_univ]
    rfl
  rw [gaussianJointMoment, hs, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The exact two-label cumulant consists of the full moment minus
the average of the two orders of the separate moments. -/
theorem referenceUV_gaussianCovarianceJointCumulant_two
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (X : Fin 2 → GaussianExternalAlgebra n d) :
    let E := externalCovarianceFunctional C
    gaussianCovarianceJointCumulant C X = E (X 0 * X 1) -
      (2 : ℂ)⁻¹ • (E (X 0) * E (X 1) + E (X 1) * E (X 0)) := by
  classical
  intro E
  let K := windowGaussianKernel C.transpose
  let hK := windowGaussianKernel_det_ne_zero C.transpose
  let Y := fun i => gaussianOccurrenceLift (X i)
  let A := gaussianJointMoment K hK Y
  have hE (Z : GaussianExternalAlgebra n d) :
      externalGaussianExpectation K hK (gaussianOccurrenceLift Z) = E Z :=
    externalCovarianceFunctional_doubled C Z
  have hA : A Finset.univ = E (X 0 * X 1) := by
    unfold A
    rw [two_blockMoment]
    change externalGaussianExpectation K hK
      (gaussianOccurrenceLift (X 0) * gaussianOccurrenceLift (X 1)) = _
    rw [← map_mul, hE]
  have hA₁ (i : Fin 2) : A {i} = E (X i) := by
    unfold A
    rw [gaussianJointMoment_singleton]
    exact hE (X i)
  let B (r : ℕ) (f : Fin 2 → Fin r) := (List.ofFn fun j : Fin r =>
    A (Finset.univ.filter fun i => f i = j)).prod
  have hs₁ : (∑ f : Fin 2 → Fin 1, if Function.Surjective f then B 1 f else 0) = A Finset.univ := by
    have h (f : Fin 2 → Fin 1) : Function.Surjective f :=
      fun y => ⟨0, Subsingleton.elim _ _⟩
    have hh (f : Fin 2 → Fin 1) (j : Fin 1) : (Finset.univ.filter fun i => f i = j) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _
    simp only [h, ite_true, B, hh, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, Fintype.sum_unique]
  have hs₂ : (∑ f : Fin 2 → Fin 2, if Function.Surjective f then B 2 f else 0) =
      E (X 0) * E (X 1) + E (X 1) * E (X 0) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun f : Fin 2 → Fin 2 => Function.Surjective f) = {![0,1], ![1,0]} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        two_surjective_labels]
    have hdiff : (![0,1] : Fin 2 → Fin 2) ≠ ![1,0] := fun he => by
      have hz := congrFun he (0 : Fin 2)
      exact (by decide : (0 : Fin 2) ≠ 1) hz
    rw [hfilter, Finset.sum_pair hdiff]
    have h₀ : (Finset.univ.filter fun i : Fin 2 => (![0,1] : Fin 2 → Fin 2) i = 0) = {0} := by decide
    have h₁ : (Finset.univ.filter fun i : Fin 2 => (![0,1] : Fin 2 → Fin 2) i = 1) = {1} := by decide
    have h₂ : (Finset.univ.filter fun i : Fin 2 => (![1,0] : Fin 2 → Fin 2) i = 0) = {1} := by decide
    have h₃ : (Finset.univ.filter fun i : Fin 2 => (![1,0] : Fin 2 → Fin 2) i = 1) = {0} := by decide
    change (List.ofFn fun j : Fin 2 => A (Finset.univ.filter fun i => ![0,1] i = j)).prod +
      (List.ofFn fun j : Fin 2 => A (Finset.univ.filter fun i => ![1,0] i = j)).prod = _
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change A (Finset.univ.filter fun i => ![0,1] i = 0) * A (Finset.univ.filter fun i => ![0,1] i = 1) +
      A (Finset.univ.filter fun i => ![1,0] i = 0) * A (Finset.univ.filter fun i => ![1,0] i = 1) = _
    rw [h₀,h₁,h₂,h₃,hA₁,hA₁]
  have hs : (Finset.range (Fintype.card (Fin 2)+1)).erase 0 = {1,2} := by decide
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  change (∑ r ∈ (Finset.range (Fintype.card (Fin 2)+1)).erase 0,
    (((-1 : ℂ)^(r-1))/(r : ℂ)) • ∑ f : Fin 2 → Fin r, if Function.Surjective f then B r f else 0) = _
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs₁, hs₂, hA]
  have h₁ : ((-1 : ℂ) ^ (1 - 1 : ℕ)) / ((1 : ℕ) : ℂ) = 1 := by norm_num
  have h₂ : ((-1 : ℂ) ^ (2 - 1 : ℕ)) / ((2 : ℕ) : ℂ) = -((2 : ℂ)⁻¹) := by norm_num [div_eq_mul_inv]
  rw [h₁, h₂, one_smul, neg_smul, sub_eq_add_neg]

private theorem externalCovarianceFunctional_internal {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (Z : Algebra n) :
    externalCovarianceFunctional C (referenceUV_externalSubstitution (d := d) 0 Z) =
      algebraMap ℂ (Algebra d) (gaussianCovarianceFunctional C Z) := by
  have h := externalCovarianceFunctional_separated (d := d) C Z 1
  simpa only [referenceUV_externalSubstitution, LinearMap.comp_zero, add_zero, map_one,
    mul_one, Algebra.smul_def] using h

/-- With zero surviving fields the two-density cumulant is exactly
the connected difference of the internal Gaussian moments. -/
theorem referenceUV_bareTwoSourceCumulant_scalar
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (X : Fin 2 → Algebra n) :
    (monomialBasis d).coord ∅
      (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution (d := d) 0 (X i))) =
        gaussianCovarianceFunctional C (X 0 * X 1) -
          gaussianCovarianceFunctional C (X 0) * gaussianCovarianceFunctional C (X 1) := by
  rw [referenceUV_gaussianCovarianceJointCumulant_two]
  rw [← map_mul, externalCovarianceFunctional_internal,
    externalCovarianceFunctional_internal, externalCovarianceFunctional_internal]
  simp only [← map_mul, ← map_add, map_sub, map_smul, smul_eq_mul]
  have h (a : ℂ) : (monomialBasis d).coord ∅ (algebraMap ℂ (Algebra d) a) = a := by
    rw [Algebra.algebraMap_eq_smul_one, ← monomialBasis_empty d, map_smul]
    simp
  simp only [h]
  ring

end TiltedIsing.Impl.RG
