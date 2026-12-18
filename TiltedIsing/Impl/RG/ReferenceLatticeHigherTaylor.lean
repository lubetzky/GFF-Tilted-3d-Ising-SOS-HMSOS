-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesExponentialPolarization
import Mathlib.Tactic

/-! # Partial factorial polarization of the carrier moments -/

public section

open Classical PowerSeries
open scoped BigOperators Polynomial

namespace TiltedIsing.Impl.RG

/-- Polarize the coupling labels while keeping the source labels independent.
The factorial applies only to the interaction-label subset. -/
theorem referenceLatticeHigherMoment_pow_coeff
    {U V : Type*} [Fintype U] [Fintype V]
    (w : Finset U → ℂ⟦X⟧) (k : ℕ) (S : Finset U) (T : Finset V) :
    ((firstSourceExternalMomentPolynomial (fun A : Finset (U ⊕ V) =>
      (A.toRight.card.factorial : ℂ) • coeff A.toRight.card (w A.toLeft))) ^ k).coeff
      (firstSourceLabelDegree (S.disjSum T)) =
    (T.card.factorial : ℂ) • coeff T.card
      (((firstSourceExternalMomentPolynomial w) ^ k).coeff (firstSourceLabelDegree S)) := by
  induction k generalizing S T with
  | zero =>
    simp only [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      eq_comm (a := (0 : (U ⊕ V) →₀ ℕ)), eq_comm (a := (0 : U →₀ ℕ)),
      firstSourceLabelDegree_eq_zero]
    by_cases hT : T = ∅
    · simp [hT]
    · have hc : T.card ≠ 0 := by simpa using hT
      by_cases hS : S = ∅ <;> simp [hS, hT, hc, Finset.disjSum_eq_empty, PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ', firstSourceMomentPolynomial_mul_coefficient, pow_succ',
      firstSourceMomentPolynomial_mul_coefficient]
    calc
      _ = ∑ A ∈ (S.disjSum T).powerset,
          ((A.toRight.card.factorial : ℂ) • coeff A.toRight.card (w A.toLeft)) *
          (((T \ A.toRight).card.factorial : ℂ) • coeff (T \ A.toRight).card
            ((firstSourceExternalMomentPolynomial w ^ k).coeff
              (firstSourceLabelDegree (S \ A.toLeft)))) := by
        apply Finset.sum_congr rfl
        intro A _
        rw [← ih (S \ A.toLeft) (T \ A.toRight)]
        apply congrArg (((A.toRight.card.factorial : ℂ) • coeff A.toRight.card (w A.toLeft)) * ·)
        apply congrArg (fun a => ((firstSourceExternalMomentPolynomial (fun B : Finset (U ⊕ V) =>
          (B.toRight.card.factorial : ℂ) • coeff B.toRight.card (w B.toLeft))) ^ k).coeff a)
        apply congrArg (fun B => firstSourceLabelDegree B)
        ext i
        cases i <;> simp
      _ = ∑ L ∈ S.powerset, ∑ R ∈ T.powerset,
          ((R.card.factorial : ℂ) • coeff R.card (w L)) *
          (((T \ R).card.factorial : ℂ) • coeff (T \ R).card
            ((firstSourceExternalMomentPolynomial w ^ k).coeff
              (firstSourceLabelDegree (S \ L)))) := by
        rw [← Finset.sum_product']
        apply Finset.sum_bij (fun A _ => (A.toLeft, A.toRight))
        · intro A hA
          have h := Finset.mem_powerset.mp hA
          have hL := Finset.toLeft_subset_toLeft h
          have hR := Finset.toRight_subset_toRight h
          exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (by simpa using hL),
            Finset.mem_powerset.mpr (by simpa using hR)⟩
        · intro A _ B _ hab
          have e := congrArg (fun p : Finset U × Finset V => p.1.disjSum p.2) hab
          simpa only [Finset.toLeft_disjSum_toRight] using e
        · intro p hp
          obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
          refine ⟨p.1.disjSum p.2, Finset.mem_powerset.mpr ?_, by simp⟩
          exact Finset.disjSum_subset.mpr ⟨by simpa using Finset.mem_powerset.mp hL,
            by simpa using Finset.mem_powerset.mp hR⟩
        · intros
          rfl
      _ = _ := by
        rw [map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro L _
        let f := w L
        let g := (firstSourceExternalMomentPolynomial w ^ k).coeff
          (firstSourceLabelDegree (S \ L))
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp_rw [smul_mul_assoc, mul_smul_comm]
        rw [firstSource_subset_card_convolution T (fun i j => (i.factorial : ℂ) •
          (j.factorial : ℂ) • (coeff i f * coeff j g)), Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact firstSource_choose_factorial_smul T.card i
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _

/-- Partial polarization carries subtraction of the unit to removal
of the normalized empty moment. -/
private theorem higherMoment_sub_one {U : Type*} [Fintype U]
    (w : Finset U → ℂ⟦X⟧) :
    firstSourceExternalMomentPolynomial (fun A => w A - if A = ∅ then 1 else 0) =
      firstSourceExternalMomentPolynomial w - 1 := by
  unfold firstSourceExternalMomentPolynomial
  simp_rw [AddMonoidAlgebra.single_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single ∅]
  · simp [firstSourceLabelDegree, AddMonoidAlgebra.one_def]
  · intro A _ hA
    simp [hA]
  · simp

/-- The logarithmic Taylor polynomial on all labels is the partial
factorial polarization of the same logarithmic Taylor polynomial with
the coupling kept as a formal variable. -/
theorem referenceLatticeHigherMoment_log_coeff
    {U V : Type*} [Fintype U] [Fintype V]
    (w : Finset U → ℂ⟦X⟧) (hw : constantCoeff (w ∅) = 1) :
    (firstSourceExternalLogMomentPolynomial (fun A : Finset (U ⊕ V) =>
      (A.toRight.card.factorial : ℂ) • coeff A.toRight.card (w A.toLeft))).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (U ⊕ V))) =
    ((Fintype.card V).factorial : ℂ) • coeff (Fintype.card V)
      ((∑ k ∈ (Finset.range (Fintype.card (U ⊕ V) + 1)).erase 0,
          (((-1 : ℂ) ^ (k - 1)) / (k : ℂ)) •
            (firstSourceExternalMomentPolynomial w - 1) ^ k).coeff
        (firstSourceLabelDegree (Finset.univ : Finset U))) := by
  let u (A : Finset U) := w A - if A = ∅ then 1 else 0
  let M (A : Finset (U ⊕ V)) := (A.toRight.card.factorial : ℂ) •
    coeff A.toRight.card (w A.toLeft)
  have hM : M ∅ = 1 := by
    change ((0 : ℕ).factorial : ℂ) • coeff 0 (w ∅) = 1
    simp [coeff_zero_eq_constantCoeff_apply, hw]
  have hMu (A : Finset (U ⊕ V)) :
      (if A = ∅ then 0 else M A) =
        (A.toRight.card.factorial : ℂ) • coeff A.toRight.card (u A.toLeft) := by
    by_cases hR : A.toRight = ∅
    · have hA : A = ∅ ↔ A.toLeft = ∅ := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := A), Finset.disjSum_eq_empty]
        simp [hR]
      by_cases hL : A.toLeft = ∅ <;>
        simp [hR, hA, hL, M, u, coeff_zero_eq_constantCoeff_apply, hw]
    · have hn : A.toRight.card ≠ 0 := by simpa using hR
      have hA : A ≠ ∅ := by
        intro h
        subst A
        exact hR rfl
      simp only [hA, ite_false, u, M, map_sub]
      split_ifs <;> simp [coeff_one, hn]
  change (firstSourceExternalLogMomentPolynomial M).coeff _ = _
  unfold firstSourceExternalLogMomentPolynomial
  have hsub : firstSourceExternalMomentPolynomial M - 1 =
      firstSourceExternalMomentPolynomial (fun A : Finset (U ⊕ V) =>
        (A.toRight.card.factorial : ℂ) • coeff A.toRight.card (u A.toLeft)) := by
    rw [firstSourceExternalMomentPolynomial_sub_one M hM]
    congr 1
    funext A
    by_cases he : A = ∅ <;> simpa only [he, ite_true, ite_false] using hMu A
  rw [hsub]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [map_sum, Finset.smul_sum, ← higherMoment_sub_one w, ← Finset.univ_disjSum_univ]
  apply Finset.sum_congr rfl
  intro k _
  rw [referenceLatticeHigherMoment_pow_coeff, Finset.card_univ, coeff_smul, smul_comm]

end TiltedIsing.Impl.RG
