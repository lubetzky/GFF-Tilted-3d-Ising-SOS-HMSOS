-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationColourSpan
public import TiltedIsing.Impl.RG.TruncatedExpectationBerezinBlocks
import Mathlib.Tactic

/-!
# The actual Gaussian functional at singular replica covariances

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] turns off covariances between partition components.
Such a covariance need not be invertible. The functional here is the actual
normalized Berezin functional of the nonsingular doubled kernel,
restricted to physical generators. Its agreement with the original Gaussian
functional is proved on the whole exterior algebra, including odd and
unbalanced insertions, rather than only on pair products.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Dimers

/-- A colour-preserving map of integrated generator spaces, specified on
the actual coordinate generators; no injectivity is needed. -/
@[expose] noncomputable def gaussianGeneratorMap {n m : ℕ}
    (b w : Fin n → Fin m) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun j =>
    if h : j.val < n then blackVector (b ⟨j.val, h⟩)
    else whiteVector (w ⟨j.val - n, by omega⟩))

@[simp] theorem gaussianGeneratorMap_black {n m : ℕ}
    (b w : Fin n → Fin m) (i : Fin n) :
    gaussianGeneratorMap b w (blackVector i) = blackVector (b i) := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he]
  rw [gaussianGeneratorMap, Module.Basis.constr_basis]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]

@[simp] theorem gaussianGeneratorMap_white {n m : ℕ}
    (b w : Fin n → Fin m) (i : Fin n) :
    gaussianGeneratorMap b w (whiteVector i) = whiteVector (w i) := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he]
  have hi : ¬n + i.val < n := by omega
  rw [gaussianGeneratorMap, Module.Basis.constr_basis]
  simp only [hi, dite_false, Nat.add_sub_cancel_left]

theorem gaussianGeneratorMap_colourWord {n m r s : ℕ}
    (b w : Fin n → Fin m) (u : Fin r → Fin n) (v : Fin s → Fin n) :
    ExteriorAlgebra.map (gaussianGeneratorMap b w) (gaussianColourWord u v) =
      gaussianColourWord (b ∘ u) (w ∘ v) := by
  simp only [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti]
  congr 1 <;> congr 1 <;> funext i <;> simp

/-- The physical Gaussian functional for every covariance, singular or
nonsingular. Its definition is normalized Berezin integration on a
nonsingular doubled kernel, composed with the physical generator inclusion.
Matrix rows are black occurrence labels and columns are white labels. -/
@[expose] noncomputable def gaussianCovarianceFunctional {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) : Algebra n →ₗ[ℂ] ℂ :=
  (gaussianExpectationLinearMap (windowGaussianKernel C.transpose)
    (windowGaussianKernel_det_ne_zero C.transpose)).comp
      (ExteriorAlgebra.map
        (gaussianGeneratorMap (windowIndex n) (windowIndex n))).toLinearMap

theorem gaussianCovarianceFunctional_colourWord {n r : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : Fin r → Fin n) :
    gaussianCovarianceFunctional C (gaussianColourWord b w) =
      pairNormalization r * (C.submatrix b w).det := by
  simp only [gaussianCovarianceFunctional, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, gaussianGeneratorMap_colourWord,
    gaussianExpectationLinearMap_apply, gaussianExpectation_colourWord_wick]
  congr 1
  congr 1
  ext i j
  simp [windowGaussianKernel_inv, windowGaussianInverse, windowIndex]

theorem gaussianCovarianceFunctional_unbalanced {n r s : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b : Fin r → Fin n) (w : Fin s → Fin n)
    (hrs : r ≠ s) :
    gaussianCovarianceFunctional C (gaussianColourWord b w) = 0 := by
  simp only [gaussianCovarianceFunctional, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, gaussianGeneratorMap_colourWord,
    gaussianExpectationLinearMap_apply]
  exact gaussianExpectation_colourWord_eq_zero_of_unbalanced _ _ _ _ hrs

/-- The doubled-kernel extension agrees with the actual original Gaussian
expectation on every insertion when the original kernel is invertible.
Consequently its use at replica masks does not change the source object. -/
theorem gaussianCovarianceFunctional_eq_gaussianExpectation {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    gaussianCovarianceFunctional K⁻¹.transpose = gaussianExpectationLinearMap K hK := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
  rw [gaussianExpectationLinearMap_apply]
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianExpectation_colourWord_wick]
    congr 1
  · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
      gaussianExpectation_colourWord_eq_zero_of_unbalanced _ _ _ _ hrs]

/-- Restricting an actual Gaussian functional to any colour-preserving
field map restricts its covariance. This holds on the whole exterior
algebra, without distinct-label, parity, or balance hypotheses. -/
theorem gaussianCovarianceFunctional_naturality {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin n → Fin m) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (gaussianGeneratorMap b w)).toLinearMap =
      gaussianCovarianceFunctional (C.submatrix b w) := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, u, v⟩, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianGeneratorMap_colourWord]
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord]
    rfl
  · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
      gaussianCovarianceFunctional_unbalanced _ _ _ hrs]

/-- The pair-ordered Wick determinant, at arbitrary possibly singular
covariance and with arbitrary possibly repeated physical field labels. -/
theorem gaussianCovarianceFunctional_pairWord {n r : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : Fin r → Fin n) :
    gaussianCovarianceFunctional C (List.ofFn fun i => pair (b i) (w i)).prod =
      (C.submatrix b w).det := by
  rw [gaussianPairWord_eq_colourWord, map_smul,
    gaussianCovarianceFunctional_colourWord, smul_eq_mul, ← mul_assoc,
    pairNormalization_mul_self, one_mul]

/-- A factorization of the actual replica Gaussian functional into actual
component expectations, including the explicitly tracked fermionic sign.
The permutation exists whenever the component colour counts balance, by
`gaussianBlock_matching_iff`. -/
theorem gaussianCovarianceFunctional_replica_factorization {q : ℕ} {A : Type*}
    [Fintype A] [LinearOrder A] (b w : Fin q → A)
    (C : Matrix (Fin q) (Fin q) ℂ) (τ : Equiv.Perm (Fin q))
    (hτ : ∀ i, b (τ i) = w i) :
    gaussianCovarianceFunctional (gaussianBlockMatrix b w C)
      (List.ofFn fun i : Fin q => pair i i).prod =
      (τ.sign : ℂ) * ∏ a : A,
        gaussianCovarianceFunctional C
          (List.ofFn fun i => pair (gaussianBlockBlackEmbedding w a τ i)
            (gaussianBlockWhiteEmbedding w a i)).prod := by
  rw [gaussianCovarianceFunctional_pairWord]
  have hi : (gaussianBlockMatrix b w C).submatrix (fun i => i) (fun i => i) =
      gaussianBlockMatrix b w C := rfl
  rw [hi, gaussianBlock_det_factorization b w C τ hτ]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [gaussianCovarianceFunctional_pairWord]
  let e := (Fintype.equivFin {i // w i = a}).symm
  have he : C.submatrix (gaussianBlockBlackEmbedding w a τ) (gaussianBlockWhiteEmbedding w a) =
      (C.submatrix (fun i : {i // w i = a} => τ i)
        (fun j : {i // w i = a} => j)).submatrix e e := by ext; rfl
  rw [he, Matrix.det_submatrix_equiv_self]

/-- Unbalanced replica components vanish for the actual functional on the
full occurrence insertion. -/
theorem gaussianCovarianceFunctional_replica_unbalanced {q : ℕ} {A : Type*}
    [Fintype A] (b w : Fin q → A) (C : Matrix (Fin q) (Fin q) ℂ) (a : A)
    (ha : Fintype.card {i // b i = a} ≠ Fintype.card {i // w i = a}) :
    gaussianCovarianceFunctional (gaussianBlockMatrix b w C)
      (List.ofFn fun i : Fin q => pair i i).prod = 0 := by
  rw [gaussianCovarianceFunctional_pairWord]
  exact gaussianBlock_det_eq_zero_of_unbalanced b w C a ha

end TiltedIsing.Impl.RG
