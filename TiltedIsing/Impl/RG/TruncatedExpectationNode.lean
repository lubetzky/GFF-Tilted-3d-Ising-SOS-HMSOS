-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import Mathlib.Tactic

/-! # Connected Gaussian expectations

Source node Theorem 5.10 [`thm:truncated_expectation_bound`].
The polynomial Brydges–Kennedy forest formula is proved internally. Complete
vertices are even, while their integrated subwords may be odd or unbalanced.
The external coefficient is extracted from the actual Berezin cumulant.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Vertex of a black integrated occurrence (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] def GaussianOccurrenceFamily.blackVertex
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (j : Fin q) : V :=
  a.owner (Fin.castAdd t (Fin.castAdd q j))

/-- Vertex of a white integrated occurrence (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] def GaussianOccurrenceFamily.whiteVertex
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (j : Fin q) : V :=
  a.owner (Fin.castAdd t (Fin.natAdd q j))

/-- The global Wick reordering factor is an actual fermionic unit sign. -/
theorem GaussianOccurrenceFamily.wickSign_is_unit_sign
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) :
    ∃ ε : ℤˣ, a.wickSign = (ε : ℂ) := by
  refine ⟨(gaussianOccurrencePermutation _ a.partition).sign *
    (-1 : ℤˣ) ^ (q * (q - 1) / 2), ?_⟩
  simp [GaussianOccurrenceFamily.wickSign, pairNormalization]

/-- The actual marked-tree sum, with external extraction performed after
the contractions and the residual determinant operation (Theorem 5.10 [`thm:truncated_expectation_bound`]).
The history carrier enforces distinct occurrences and endpoint compatibility;
its sign is the product of genuine determinant cofactor signs. -/
@[expose] noncomputable def gaussianMarkedTreeCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  ∑ S ∈ wickSpanningTrees (V := V),
    ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      (monomialBasis d).coord externalMonomial
        (((a.wickSign * (contractionHistorySign h : ℂ)) *
          contractionCovarianceProduct (C.submatrix b w) h *
            ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S a.blackVertex a.whiteVertex (C.submatrix b w) s h).det) •
          ExteriorAlgebra.ιMulti ℂ t e)

/-- Transfer of the proved marked-tree formula to the actual physical
Berezin cumulant with its actual external Grassmann coefficients. -/
theorem GaussianOccurrenceFamily.physical_tree_expansion
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (heven : ∀ i, Even (a.words i).length) :
    gaussianCovarianceJointCumulant C (a.insertion (gaussianPhysicalSourceVectors b w e)) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          (((a.wickSign * (contractionHistorySign h : ℂ)) *
            contractionCovarianceProduct (C.submatrix b w) h *
              ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S a.blackVertex a.whiteVertex (C.submatrix b w) s h).det) •
            ExteriorAlgebra.ιMulti ℂ t e) := by
  rw [a.physical_cumulant b w e C heven]
  change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
    (C.submatrix b w)) • _ = _
  rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
  simp_rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  ring

/-- The prescribed external coefficient of the actual source cumulant is
the marked-tree sum, with no factorization or Wick premise added. -/
theorem gaussianTruncatedExternalCoefficient_tree_expansion
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.det ≠ 0)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length) (externalMonomial : Finset (Fin (2 * d))) :
    gaussianTruncatedExternalCoefficient K hK
      (a.insertion (gaussianPhysicalSourceVectors b w e)) externalMonomial =
      gaussianMarkedTreeCoefficient a b w e K⁻¹.transpose externalMonomial := by
  unfold gaussianTruncatedExternalCoefficient
  rw [← gaussianCovarianceJointCumulant_eq_gaussianJointCumulant K hK,
    a.physical_tree_expansion b w e _ heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

/-- No integrated occurrence at a vertex means no possible incident tree
edge. This is the empty-input clause for the actual source cumulant. -/
theorem gaussianTruncatedExternalCoefficient_eq_zero_of_empty_vertex
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V] {m q d t : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.det ≠ 0)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length) (externalMonomial : Finset (Fin (2 * d)))
    (v : V) (hb : ∀ i, a.blackVertex i ≠ v) (hw : ∀ i, a.whiteVertex i ≠ v) :
    gaussianTruncatedExternalCoefficient K hK
      (a.insertion (gaussianPhysicalSourceVectors b w e)) externalMonomial = 0 := by
  unfold gaussianTruncatedExternalCoefficient
  rw [← gaussianCovarianceJointCumulant_eq_gaussianJointCumulant K hK,
    a.physical_cumulant b w e _ heven]
  change (monomialBasis d).coord externalMonomial
    ((a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
      (K⁻¹.transpose.submatrix b w)) • _) = 0
  rw [gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex _ _ _ v hb hw,
    mul_zero, zero_smul, map_zero]

/-- Source node `thm:truncated_expectation_bound` (Theorem 5.10 [`thm:truncated_expectation_bound`]).
A nontrivial finite vertex carrier is precisely the source's `n ≥ 2`.
Covariances are arbitrary, including singular ones; their actual Berezin
realization and agreement with the original Gaussian are proved above.
The occurrence lists permit arbitrary repeated physical labels and external
interleavings. External extraction follows the connected operation. -/
theorem truncatedExpectationBound :
    (∀ {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V] {m q d t : ℕ},
      ∀ (C : Matrix (Fin m) (Fin m) ℂ)
        (a : GaussianOccurrenceFamily V (q + q + t))
        (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d),
      (∀ i, Even (a.words i).length) →
      ∀ externalMonomial : Finset (Fin (2 * d)),
        (monomialBasis d).coord externalMonomial
          (gaussianCovarianceJointCumulant C
            (a.insertion (gaussianPhysicalSourceVectors b w e))) =
            gaussianMarkedTreeCoefficient a b w e C externalMonomial ∧
        (∀ v : V, (∀ i, a.blackVertex i ≠ v) → (∀ i, a.whiteVertex i ≠ v) →
          gaussianCovarianceJointCumulant C
            (a.insertion (gaussianPhysicalSourceVectors b w e)) = 0)) ∧
    (∀ {m d : ℕ}, ∀ C : Matrix (Fin m) (Fin m) ℂ,
      gaussianCovarianceJointCumulant (d := d) C
        (fun _ : Fin 1 => (1 : GaussianExternalAlgebra m d)) = 1) := by
  constructor
  · intro V _ _ _ m q d t C a b w e heven externalMonomial
    constructor
    · rw [a.physical_tree_expansion b w e C heven]
      simp only [map_sum, gaussianMarkedTreeCoefficient]
    · intro v hb hw
      rw [a.physical_cumulant b w e C heven]
      change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
        (C.submatrix b w)) • _ = 0
      rw [gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex _ _ _ v hb hw,
        mul_zero, zero_smul]
  · intro m d C
    unfold gaussianCovarianceJointCumulant
    simp only [map_one]
    exact gaussianJointCumulant_unit_singleton _ _

end TiltedIsing.Impl.RG
