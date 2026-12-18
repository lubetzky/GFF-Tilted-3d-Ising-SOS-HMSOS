-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationConnected
public import TiltedIsing.Impl.RG.TruncatedExpectationWickPolynomial
import Mathlib.Tactic

/-!
# The marked tree expansion of the Gaussian replica projection

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: apply partition Möbius inversion to the actual covariance
determinant, then collect each mixed derivative as a sum over distinct
occurrence markings. This module does not identify replica projection with
the cumulant of even complete vertices with external Grassmann coefficients;
that separate factorization argument is still required for the source node.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Covariance of independent Gaussian replicas on the partition blocks:
cross-block contractions are zero, and all other entries are unchanged. -/
@[expose] noncomputable def gaussianReplicaMatrix {q : ℕ} (P : Setoid V)
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if P (b i) (w j) then C₀ i j else 0

/-- Partition Möbius projection of the actual replica Wick moments. The
proof below derives its marked tree formula; this definition does not assume
the tree formula or replace the covariance by tree weights. -/
@[expose] noncomputable def gaussianReplicaConnectedMoment {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  ∑ P : Setoid V, (wickPartitionCoefficient P : ℝ) •
    (gaussianReplicaMatrix P b w C₀).det

theorem eval_partitionMask_pair (P : Setoid V) (i j : V) :
    eval (fun _ => (1 : ℝ)) (wickPartitionMask P (forestPairPolynomial i j)) =
      if P i j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [forestPairPolynomial]
  · simp only [forestPairPolynomial, dif_neg hij, wickPartitionMask_X]
    have he : P (forestPairOfNe i j hij).1.1 (forestPairOfNe i j hij).1.2 ↔ P i j := by
      unfold forestPairOfNe
      split_ifs
      · rfl
      · exact P.comm'
    simp only [he]
    split_ifs <;> simp

theorem eval_partitionMask_polynomial (P : Setoid V)
    (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun _ => (1 : ℝ)) (wickPartitionMask P p) =
      eval (fun e : ForestPair V => if P e.1.1 e.1.2 then (1 : ℝ) else 0) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e hp =>
    simp only [map_mul, hp, wickPartitionMask_X, eval_X]
    split_ifs <;> simp

theorem gaussianMomentMatrix_partition {q : ℕ} (P : Setoid V)
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    gaussianMomentMatrix b w C₀
      (fun e : ForestPair V => if P e.1.1 e.1.2 then (1 : ℝ) else 0) =
      gaussianReplicaMatrix P b w C₀ := by
  ext i j
  have he := eval_partitionMask_pair P (b i) (w j)
  rw [eval_partitionMask_polynomial] at he
  simp only [gaussianMomentMatrix, he, gaussianReplicaMatrix]
  split_ifs <;> simp

/-- The replica projection is the connected polynomial with exactly the
Wick coefficients, including every covariance and determinant sign. -/
theorem gaussianReplicaConnectedMoment_eq_polynomial {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w C₀ =
      ∑ σ : Equiv.Perm (Fin q),
        eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial (gaussianMomentMonomial b w σ)) •
          gaussianMomentCoefficient C₀ σ := by
  simp only [wickConnectedPolynomial, map_sum, map_mul, eval_C, Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold gaussianReplicaConnectedMoment
  apply Finset.sum_congr rfl
  intro P _
  simp only [mul_smul, ← Finset.smul_sum]
  rw [← gaussianMomentMatrix_partition P b w C₀, ← gaussianMomentPolynomial_eq_det]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [eval_partitionMask_polynomial]

/-- The marked-tree expansion of the actual replica determinant projection.
The remaining determinant has size `q - S.card`, since `S.toList.length =
S.card`. Its entries retain the original forest interpolation. -/
theorem gaussianReplicaConnectedMoment_marked_tree_expansion {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w C₀ =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          ∑ h : ContractionHistory q S.toList.length,
            contractionHistoryWeight S.toList b w C₀ h *
              eval (fun e : ForestPair V => (forestInterpolation
                (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
                (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
                e.1.1 e.1.2 : ℂ)) (contractionHistoryMinor S.toList b w C₀ h) := by
  rw [gaussianReplicaConnectedMoment_eq_polynomial,
    polynomial_connected_forest_formula_coefficients]
  apply Finset.sum_congr rfl
  intro S _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s =>
    gaussianMoment_derivative_eq_marked_sum S.toList b w C₀ _

end TiltedIsing.Impl.RG
