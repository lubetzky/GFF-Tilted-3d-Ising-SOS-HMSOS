-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityShiftedExpansion
import Mathlib.Tactic

/-! # Balanced and unbalanced terms in the shifted expansion

The connected functional acts on the actual exterior
word, so unbalanced integrated terms vanish before any spatial limit.
Balanced terms are the connected Wick determinant with the external word
retained. No balance hypothesis is imposed on an individual vertex.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Unequal total black and white counts give zero for every mask, hence
for the connected functional. This is a theorem about the actual Berezin
functional, independent of the ordering and parity of its external word.
-/
theorem diracConnectedFunctional_unbalanced
    {V : Type*} [Fintype V] {n d r s t : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V)
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d)
    (hrs : r ≠ s) :
    diracConnectedFunctional C owner (gaussianExternalWord b w e) = 0 := by
  simp only [diracConnectedFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    externalCovarianceFunctional_word,
    gaussianCovarianceFunctional_unbalanced _ _ _ hrs, zero_smul, smul_zero,
    Finset.sum_const_zero]

/-- Balanced complete-word evaluation of the actual connected functional.
The owners in the determinant are the owners of the original occurrences.
-/
theorem diracConnectedFunctional_balanced
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d q t : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (owner : Fin n → V)
    (b w : Fin q → Fin n) (e : Fin t → GeneratorSpace d) :
    diracConnectedFunctional C owner (gaussianExternalWord b w e) =
      (pairNormalization q * gaussianReplicaConnectedMoment
        (owner ∘ b) (owner ∘ w) (C.submatrix b w)) •
        ExteriorAlgebra.ιMulti ℂ t e := by
  have hmask (P : Setoid V) :
      (gaussianBlockMatrix (fun i => Quotient.mk P (owner i))
        (fun i => Quotient.mk P (owner i)) C).submatrix b w =
      gaussianReplicaMatrix P (owner ∘ b) (owner ∘ w) (C.submatrix b w) := by
    ext i j
    simp only [gaussianBlockMatrix, gaussianReplicaMatrix, Matrix.submatrix_apply,
      Function.comp_apply, Quotient.eq]
  simp only [diracConnectedFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    externalCovarianceFunctional_word, gaussianCovarianceFunctional_colourWord,
    hmask, smul_smul]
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

/-- Physical covariance on an arbitrary full occurrence carrier, including
unused colour copies. It is diagonal in the two independent flavors.
-/
@[expose] noncomputable def diracSlotCovariance
    {V : Type*} {n : ℕ} (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (x : V → ℤ × ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if χ i = χ j then g (χ i) (x (owner i) - x (owner j)) else 0

/-- Balanced pure words in the expansion have absolutely summable actual
connected coefficients. This allows repeated physical labels and every
distribution of integrated fields among the complete vertices.
-/
theorem diracConnectedFunctional_balanced_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d q t : ℕ}
    (root : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (b w : Fin q → Fin n) (e : Fin t → GeneratorSpace d)
    (s : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖(monomialBasis d).coord s
        (diracConnectedFunctional (diracSlotCovariance owner χ g x.val) owner
          (gaussianExternalWord b w e))‖) := by
  have h := (diracReplicaLattice_absolute_summability root (owner ∘ b) (owner ∘ w)
    (χ ∘ b) (χ ∘ w) g hg).of_norm.mul_left
      (pairNormalization q * (monomialBasis d).coord s (ExteriorAlgebra.ιMulti ℂ t e))
  dsimp only [DiracOccurrencePositions]
  convert h.norm using 1
  funext x
  rw [diracConnectedFunctional_balanced, map_smul, smul_eq_mul]
  congr 1
  have hm : (diracSlotCovariance owner χ g x.val).submatrix b w =
      diracWickLatticeMatrix (owner ∘ b) (owner ∘ w) (χ ∘ b) (χ ∘ w) g x.val := rfl
  rw [hm]
  ring

/-- Both balanced and unbalanced pure complete words are summable. The
unbalanced case is proved zero, rather than omitted from the expansion.
-/
theorem diracConnectedFunctional_word_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d r s t : ℕ}
    (root : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d)
    (S : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖(monomialBasis d).coord S
        (diracConnectedFunctional (diracSlotCovariance owner χ g x.val) owner
          (gaussianExternalWord b w e))‖) := by
  by_cases hrs : r = s
  · subst s
    exact diracConnectedFunctional_balanced_summable root owner χ g hg b w e S
  · simp only [diracConnectedFunctional_unbalanced _ _ _ _ _ hrs, map_zero, norm_zero]
    exact summable_zero

/-- Every fixed joint polynomial has a summable connected covariance-mask
coefficient. Separated colour words span the whole exterior algebra, so
this includes the full shifted quartic product without choosing balanced
terms or suppressing any integrated/external generator choices.
-/
theorem diracConnectedFunctional_polynomial_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d : ℕ}
    (root : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (F : GaussianExternalAlgebra n d) (S : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖(monomialBasis d).coord S
        (diracConnectedFunctional (diracSlotCovariance owner χ g x.val) owner F)‖) := by
  have hF : F ∈ Submodule.span ℂ
      (gaussianExternalWordsOn (n := n) (d := d) Set.univ) := by
    rw [gaussianExternalWordsOn_univ_span]
    trivial
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨r, s, t, b, w, e, _, _, rfl⟩ := hF
    exact diracConnectedFunctional_word_summable root owner χ g hg b w e S
  | zero => simpa using (summable_zero : Summable
      (fun _ : DiracOccurrencePositions root => (0 : ℝ)))
  | add F G _ _ hF hG =>
    simpa only [map_add] using (hF.of_norm.add hG.of_norm).norm
  | smul c F _ hF =>
    simpa only [map_smul, smul_eq_mul] using (hF.of_norm.mul_left c).norm

/-- Actual cumulants of arbitrary fixed supported complete even words
have a summable anchored coefficient, including fully shifted vertices.
The covariance-mask projection and connectivity are proved dependencies,
not assumptions on these cumulants.
-/
theorem diracOccurrenceCumulant_polynomial_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N n d : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V N)
    (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (v : Fin N → (GeneratorSpace n × GeneratorSpace d))
    (heven : ∀ i, Even (a.words i).length)
    (hsupport : ∀ i, a.insertion v i ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i}))
    (S : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖(monomialBasis d).coord S
        (gaussianCovarianceJointCumulant (diracSlotCovariance owner χ g x.val)
          (a.insertion v))‖) := by
  have h := (diracConnectedFunctional_polynomial_summable root owner χ g hg
    (ExteriorAlgebra.ιMulti ℂ N v) S).of_norm.mul_left
      (((gaussianOccurrencePermutation _ a.partition).sign : ℂ))
  simpa only [diracOccurrenceCumulant_eq_connectedFunctional a _ owner v heven hsupport,
    map_smul, smul_eq_mul] using h.norm

/-- Supported even complete insertions have summable actual cumulants,
without first expressing their generators as pure occurrence terms.
In particular the generators may be sums of integrated and external fields.
-/
theorem diracSupportedCumulant_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n d : ℕ}
    (root : V) (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (r : V → ℕ) (v : (i : V) → Fin (r i) → (GeneratorSpace n × GeneratorSpace d))
    (heven : ∀ i, Even (r i))
    (hsupport : ∀ i, ExteriorAlgebra.ιMulti ℂ (r i) (v i) ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | owner j = i}))
    (S : Finset (Fin (2 * d))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖(monomialBasis d).coord S
        (gaussianCovarianceJointCumulant (diracSlotCovariance owner χ g x.val)
          (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)))‖) := by
  have h := diracConnectedFunctional_polynomial_summable root owner χ g hg
    (((Finset.univ.sort (· ≤ ·)).map
      (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod) S
  convert h using 1
  funext x
  rw [gaussianCovarianceJointCumulant_eq_replica_of_supported _ owner r v heven hsupport]
  simp only [diracConnectedFunctional, LinearMap.sum_apply, LinearMap.smul_apply]

end TiltedIsing.Impl.RG
