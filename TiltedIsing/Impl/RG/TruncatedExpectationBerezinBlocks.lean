-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationBlocks
public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance
public import TiltedIsing.Impl.RG.TruncatedExpectationGaussianExternal
import Mathlib.Tactic

/-!
# Actual Berezin realizations of replica block factorization

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Masking a covariance can make it singular, even when
the original kernel is nonsingular. We use the doubled-kernel
realization, which is nonsingular for every covariance. Thus the expectations
below are actual normalized Berezin integrals, including at singular replica
points. Independent black and white block maps retain the unbalanced case.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Dimers

/-- Wick's rule on a finite arbitrary occurrence carrier, in black-row,
white-column covariance convention, for the actual doubled Berezin kernel.
The enumeration specifies only the order of the even pairs. -/
theorem windowGaussianExpectation_wick_occurrences {n : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] (C : Matrix (Fin n) (Fin n) ℂ)
    (b w : J ↪ Fin n) :
    windowGaussianExpectation C.transpose
      (List.ofFn fun i : Fin (Fintype.card J) =>
        pair (windowIndex n (b ((Fintype.equivFin J).symm i)))
          (windowIndex n (w ((Fintype.equivFin J).symm i)))).prod =
      (C.submatrix b w).det := by
  let e := (Fintype.equivFin J).symm
  have h := windowGaussianExpectation_wick C.transpose
    (e.toEmbedding.trans b) (e.toEmbedding.trans w)
  change _ = ((C.submatrix b w).submatrix e e).det at h
  rw [Matrix.det_submatrix_equiv_self] at h
  exact h

/-- The complete occurrence-pair insertion. Its replica covariance is
allowed to be singular: the normalized expectation still uses a nonsingular
doubled kernel, rather than division by the replica determinant. -/
theorem windowGaussianExpectation_full_pairs {q : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) :
    windowGaussianExpectation C.transpose
      (List.ofFn fun i : Fin q => pair (windowIndex q i) (windowIndex q i)).prod =
      C.det := by
  have h := windowGaussianExpectation_wick C.transpose
    (Function.Embedding.refl (Fin q)) (Function.Embedding.refl (Fin q))
  have he : (Matrix.of fun i j : Fin q => C.transpose j i) = C := by ext; rfl
  simpa only [Function.Embedding.refl_apply, he] using h

/-- Actual normalized Berezin expectation with replica blocks vanishes
when any block has unequal colour counts. No individual-vertex balance or
integrated-parity hypothesis is used. -/
theorem windowGaussianExpectation_replica_unbalanced {q : ℕ} {A : Type*}
    [Fintype A] (b w : Fin q → A) (C : Matrix (Fin q) (Fin q) ℂ) (a : A)
    (ha : Fintype.card {i // b i = a} ≠ Fintype.card {i // w i = a}) :
    windowGaussianExpectation (gaussianBlockMatrix b w C).transpose
      (List.ofFn fun i : Fin q => pair (windowIndex q i) (windowIndex q i)).prod = 0 := by
  rw [windowGaussianExpectation_full_pairs]
  exact gaussianBlock_det_eq_zero_of_unbalanced b w C a ha

/-- Canonical finite enumeration of the white occurrence fibre of a
replica block (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def gaussianBlockWhiteEmbedding {q : ℕ} {A : Type*}
    [DecidableEq A] (w : Fin q → A) (a : A) :
    Fin (Fintype.card {i // w i = a}) ↪ Fin q :=
  (Fintype.equivFin {i // w i = a}).symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- The black occurrence enumeration paired with a block's white
enumeration. The permutation retains the global fermionic reordering sign. -/
@[expose] noncomputable def gaussianBlockBlackEmbedding {q : ℕ} {A : Type*}
    [DecidableEq A] (w : Fin q → A) (a : A) (τ : Equiv.Perm (Fin q)) :
    Fin (Fintype.card {i // w i = a}) ↪ Fin q :=
  (gaussianBlockWhiteEmbedding w a).trans τ.toEmbedding

/-- Factorization into actual normalized block Berezin expectations. The
only compatibility condition specifies how rows are enumerated, and the
preceding matching theorem constructs such a permutation exactly when the
block counts balance. The sign is proved by row permutation, not assumed. -/
theorem windowGaussianExpectation_replica_factorization {q : ℕ} {A : Type*}
    [Fintype A] [LinearOrder A] (b w : Fin q → A)
    (C : Matrix (Fin q) (Fin q) ℂ) (τ : Equiv.Perm (Fin q))
    (hτ : ∀ i, b (τ i) = w i) :
    windowGaussianExpectation (gaussianBlockMatrix b w C).transpose
      (List.ofFn fun i : Fin q => pair (windowIndex q i) (windowIndex q i)).prod =
      (τ.sign : ℂ) * ∏ a : A,
        windowGaussianExpectation C.transpose
          (List.ofFn fun i =>
            pair (windowIndex q (gaussianBlockBlackEmbedding w a τ i))
              (windowIndex q (gaussianBlockWhiteEmbedding w a i))).prod := by
  rw [windowGaussianExpectation_full_pairs, gaussianBlock_det_factorization b w C τ hτ]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [windowGaussianExpectation_wick]
  let e := (Fintype.equivFin {i // w i = a}).symm
  have he : (Matrix.of fun i j =>
      C.transpose (gaussianBlockWhiteEmbedding w a j) (gaussianBlockBlackEmbedding w a τ i)) =
      (C.submatrix (fun i : {i // w i = a} => τ i)
        (fun j : {i // w i = a} => j)).submatrix e e := by
    ext i j
    rfl
  rw [he, Matrix.det_submatrix_equiv_self]

/-- The block Wick identity retains the actual external coefficient in
the full anticommuting exterior algebra. This is coefficient-valued Berezin
integration, and hence coefficient extraction can be performed afterwards. -/
theorem externalGaussianExpectation_window_wick {q r d : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (b w : Fin r ↪ Fin q) (E : Algebra d) :
    externalGaussianExpectation (windowGaussianKernel C.transpose)
      (windowGaussianKernel_det_ne_zero C.transpose)
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace (q + q)) (GeneratorSpace d))
        (List.ofFn fun i => pair (windowIndex q (b i)) (windowIndex q (w i))).prod *
       ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace (q + q)) (GeneratorSpace d)) E) =
      (C.submatrix b w).det • E := by
  rw [externalGaussianExpectation_separated]
  change windowGaussianExpectation C.transpose _ • E = _
  rw [windowGaussianExpectation_wick]
  rfl

end TiltedIsing.Impl.RG
