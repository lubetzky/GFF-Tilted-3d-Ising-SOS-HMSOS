-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # Input activities multiply the actual connected Berezin coefficient

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Scalar input weights are extracted
from the actual ordered-partition cumulant, not from a majorant.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

private theorem list_weighted_product {I A : Type*} [Ring A] [Algebra ℂ A]
    (l : List I) (c : I → ℂ) (X : I → A) :
    (l.map (fun i => c i • X i)).prod =
      (l.map c).prod • (l.map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [smul_mul_smul_comm]

/-- Activities factor once per complete input, irrespective of its
integrated colour balance or external coefficient. -/
theorem firstTreeCovarianceCumulant_smul_inputs {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (c : V → ℂ)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => c i • X i) =
      (∏ i, c i) • gaussianCovarianceJointCumulant C X := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun i => c i • X i)).prod =
        (∏ i ∈ S, c i) • externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod := by
    rw [list_weighted_product,map_smul]
    congr 1
    exact ((Finset.sort_perm_toList S (· ≤ ·)).map c).prod_eq.trans
      (Finset.prod_map_toList S c)
  have ht {r : ℕ} (f : V → Fin r) :
      (List.ofFn fun j : Fin r => externalCovarianceFunctional C
        (((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map
          (fun i => c i • X i)).prod).prod =
      (∏ i, c i) • (List.ofFn fun j : Fin r => externalCovarianceFunctional C
        (((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map X).prod).prod := by
    simp_rw [hm]
    have h := list_weighted_product (List.ofFn (fun j : Fin r => j))
      (fun j => ∏ i ∈ Finset.univ.filter (fun i => f i = j), c i)
      (fun j => externalCovarianceFunctional C
        (((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map X).prod)
    simp only [List.map_ofFn,Function.comp_def] at h
    rw [h]
    congr 1
    simp only [List.prod_ofFn]
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    simp
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  simp_rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hs : Function.Surjective f
  · simp only [hs,ite_true,ht]
    exact smul_comm _ _ _
  · simp [hs]

end TiltedIsing.Impl.RG
