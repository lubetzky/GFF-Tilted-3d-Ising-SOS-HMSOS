-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceWords
public import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # Balanced occurrences with external fields

Theorem 5.10 [`thm:truncated_expectation_bound`]. The full carrier has exactly q black, q white and t
external occurrences. Integrated occurrences are distinct labels even when
their physical fields agree. Their vertex lists retain arbitrary original
interleaving of black, white and external generators.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Canonical complete occurrence word, with all black occurrences first,
then all white occurrences, then the external generators. The permutation
of vertex words records their actual order in the source monomials. -/
@[expose] noncomputable def gaussianSourceVectors {q d t : ℕ}
    (e : Fin t → GeneratorSpace d) :
    Fin (q + q + t) → (GeneratorSpace (q + q) × GeneratorSpace d) :=
  Fin.append
    (Fin.append (fun i : Fin q => (blackVector (Fin.castAdd q i), 0))
      (fun j : Fin q => (whiteVector (Fin.natAdd q j), 0)))
    (fun j => (0, e j))

/-- Canonical reassembly is exactly the separated integrated/external word. -/
theorem gaussianSourceVectors_word {q d t : ℕ} (e : Fin t → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ (q + q + t) (gaussianSourceVectors e) =
      gaussianExternalWord (Fin.castAdd q) (Fin.natAdd q) e := by
  unfold gaussianExternalWord gaussianColourWord
  simp only [map_mul, ExteriorAlgebra.map_apply_ιMulti]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1

private theorem colour_support_black {n : ℕ} (S : Set (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (blackVector i) ∈ Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨1, 0, (fun _ => i), Fin.elim0, (fun _ => hi), (fun j => j.elim0), rfl⟩
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply, Function.comp_def] using h

private theorem colour_support_white {n : ℕ} (S : Set (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (whiteVector i) ∈ Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨0, 1, Fin.elim0, (fun _ => i), (fun j => j.elim0), (fun _ => hi), rfl⟩
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply, Function.comp_def] using h

/-- Each canonical integrated occurrence has exactly its declared vertex
support; an external occurrence has zero integrated part. -/
theorem gaussianSourceVectors_support {V : Type*} {q d t : ℕ}
    (owner : Fin (q + q + t) → V) (e : Fin t → GeneratorSpace d)
    (i : Fin (q + q + t)) :
    ExteriorAlgebra.ι ℂ (gaussianSourceVectors e i).1 ∈ Submodule.span ℂ
      (gaussianColourWordsOn {j : Fin (q + q) | owner (Fin.castAdd t j) = owner i}) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [gaussianSourceVectors, Fin.append_left, Fin.append_right, Prod.fst] using colour_support_black
        {a | owner (Fin.castAdd t a) = owner (Fin.castAdd t (Fin.castAdd q j))}
        (Fin.castAdd q j) rfl
    · simpa only [gaussianSourceVectors, Fin.append_left, Fin.append_right, Prod.fst] using colour_support_white
        {a | owner (Fin.castAdd t a) = owner (Fin.castAdd t (Fin.natAdd q j))}
        (Fin.natAdd q j) rfl
  · simp [gaussianSourceVectors]

/-- Support of every actual complete vertex is derived from its occurrence
lists, without a block-factorization premise. -/
theorem GaussianOccurrenceFamily.source_insertion_supported
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (e : Fin t → GeneratorSpace d) (i : V) :
    a.insertion (gaussianSourceVectors e) i ∈ Submodule.span ℂ
      (gaussianExternalWordsOn {j : Fin (q + q) | a.owner (Fin.castAdd t j) = i}) := by
  rw [a.insertion_eq]
  apply gaussianExternalWordsOn_monomial
  intro j
  have hi := a.support i ((a.words i).get j) (List.get_mem _ _)
  simpa only [Function.comp_apply, hi] using
    gaussianSourceVectors_support a.owner e ((a.words i).get j)

/-- The fermionic unit multiplying the canonical Wick determinant when
all complete vertices are reassembled. -/
@[expose] noncomputable def GaussianOccurrenceFamily.wickSign
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) : ℂ :=
  ((gaussianOccurrencePermutation _ a.partition).sign : ℂ) * pairNormalization q

/-- The actual covariance-mask moment is the replica determinant with its
actual global fermionic sign and external coefficient retained. -/
theorem GaussianOccurrenceFamily.source_mask_moment
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin (q + q)) (Fin (q + q)) ℂ) (P : Setoid V) :
    externalCovarianceFunctional
      (gaussianBlockMatrix (fun j => Quotient.mk P (a.owner (Fin.castAdd t j)))
        (fun j => Quotient.mk P (a.owner (Fin.castAdd t j))) C)
      (((Finset.univ.sort (· ≤ ·)).map (a.insertion (gaussianSourceVectors e))).prod) =
      (a.wickSign * (gaussianReplicaMatrix P
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q j)))
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q j)))
        (C.submatrix (Fin.castAdd q) (Fin.natAdd q))).det) •
          ExteriorAlgebra.ιMulti ℂ t e := by
  have hmat :
      (gaussianBlockMatrix (fun j => Quotient.mk P (a.owner (Fin.castAdd t j)))
        (fun j => Quotient.mk P (a.owner (Fin.castAdd t j))) C).submatrix
          (Fin.castAdd q) (Fin.natAdd q) =
      gaussianReplicaMatrix P
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q j)))
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q j)))
        (C.submatrix (Fin.castAdd q) (Fin.natAdd q)) := by
    ext i j
    simp only [gaussianBlockMatrix, Matrix.submatrix_apply, gaussianReplicaMatrix,
      Quotient.eq]
  rw [a.product, map_smul, gaussianSourceVectors_word,
    externalCovarianceFunctional_word, gaussianCovarianceFunctional_colourWord,
    smul_smul, hmat, wickSign, mul_assoc]

/-- The actual Berezin cumulant of complete even vertices, with all
external coefficients retained, is the connected replica determinant. -/
theorem GaussianOccurrenceFamily.source_cumulant
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin (q + q)) (Fin (q + q)) ℂ)
    (heven : ∀ i, Even (a.words i).length) :
    gaussianCovarianceJointCumulant C (a.insertion (gaussianSourceVectors e)) =
      (a.wickSign * gaussianReplicaConnectedMoment
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.castAdd q j)))
        (fun j : Fin q => a.owner (Fin.castAdd t (Fin.natAdd q j)))
        (C.submatrix (Fin.castAdd q) (Fin.natAdd q))) •
          ExteriorAlgebra.ιMulti ℂ t e := by
  have hs := gaussianCovarianceJointCumulant_eq_replica_of_supported C
    (fun j => a.owner (Fin.castAdd t j)) (fun i => (a.words i).length)
    (fun i => gaussianSourceVectors e ∘ (a.words i).get) heven
    (fun i => by rw [← a.insertion_eq]; exact a.source_insertion_supported e i)
  simp_rw [← a.insertion_eq] at hs
  rw [hs]
  simp_rw [a.source_mask_moment, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  simp only [gaussianReplicaConnectedMoment, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  have hc : (wickPartitionCoefficient P : ℂ) = ((wickPartitionCoefficient P : ℝ) : ℂ) :=
    (gaussianOrderedPartitionCoefficient_eq_mobius P).symm.trans
      (gaussianOrderedPartitionCoefficient_eq_real_mobius P)
  rw [hc]
  ring

end TiltedIsing.Impl.RG
