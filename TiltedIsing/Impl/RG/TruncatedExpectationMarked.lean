-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationContractions
import Mathlib.Tactic

/-!
# Iterated marked contractions

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: each derivative contracts one black and one white
occurrence, and Wick's rule leaves the complementary determinant. Occurrences
are deleted after use. No balance or parity condition is placed on an
individual vertex; `b` and `w` independently assign occurrences to vertices.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {E V R : Type*} [CommRing R] [LinearOrder V]

/-- The actual covariance matrix as a polynomial in unordered vertex-pair
variables (source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). Same-vertex entries are unchanged. -/
@[expose] noncomputable def wickMatrixPolynomial {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) R) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ForestPair V) R) :=
  fun i j => if h : b i = w j then C (C₀ i j)
    else X (forestPairOfNe (b i) (w j) h) * C (C₀ i j)

/-- A contraction can mark an edge only when the contracted occurrences
belong to its two endpoints. The coefficient is the original covariance. -/
@[expose] noncomputable def markedCovariance {q : ℕ} (e : ForestPair V)
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) R) (i j : Fin q) : R :=
  if h : b i = w j then 0
  else if forestPairOfNe (b i) (w j) h = e then C₀ i j else 0

theorem pderiv_wickMatrixPolynomial {q : ℕ} (e : ForestPair V)
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) R) (i j : Fin q) :
    pderiv e (wickMatrixPolynomial b w C₀ i j) = C (markedCovariance e b w C₀ i j) := by
  unfold wickMatrixPolynomial markedCovariance
  split_ifs with h he
  · simp
  · simp [pderiv_mul, he]
  · simp [pderiv_mul, pderiv_X_of_ne he]

/-- Restricting the occurrence labels and covariance restricts precisely the
same polynomial matrix; it does not introduce a new covariance convention. -/
theorem wickMatrixPolynomial_submatrix {q : ℕ}
    (b w : Fin (q + 1) → V) (C₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) R)
    (i j : Fin (q + 1)) :
    (wickMatrixPolynomial b w C₀).submatrix i.succAbove j.succAbove =
      wickMatrixPolynomial (b ∘ i.succAbove) (w ∘ j.succAbove)
        (C₀.submatrix i.succAbove j.succAbove) := rfl

/-- Ordered mixed partial derivatives over an arbitrary coefficient ring. -/
@[expose] noncomputable def wickHistoryDerivative (es : List E)
    (p : MvPolynomial E R) : MvPolynomial E R :=
  es.foldl (fun q e => pderiv e q) p

@[simp] theorem wickHistoryDerivative_nil (p : MvPolynomial E R) :
    wickHistoryDerivative [] p = p := rfl

@[simp] theorem wickHistoryDerivative_cons (e : E) (es : List E)
    (p : MvPolynomial E R) :
    wickHistoryDerivative (e :: es) p = wickHistoryDerivative es (pderiv e p) := rfl

@[simp] theorem wickHistoryDerivative_zero (es : List E) :
    wickHistoryDerivative es (0 : MvPolynomial E R) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa using ih

theorem wickHistoryDerivative_sum {I : Type*} (es : List E) (s : Finset I)
    (p : I → MvPolynomial E R) :
    wickHistoryDerivative es (∑ i ∈ s, p i) =
      ∑ i ∈ s, wickHistoryDerivative es (p i) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => simp only [wickHistoryDerivative_cons, map_sum, ih]

theorem wickHistoryDerivative_C_mul (es : List E) (c : R) (p : MvPolynomial E R) :
    wickHistoryDerivative es (C c * p) = C c * wickHistoryDerivative es p := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => simp only [wickHistoryDerivative_cons, pderiv_C_mul, ih]

/-- Successive marked contractions of the covariance determinant, with its
cofactor signs. The empty remaining occurrence set has determinant one;
attempting an additional contraction gives zero. Deletion at each step
excludes every repeated occurrence. This is the derivative expansion, before
the moment–cumulant relation selects connected forests (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def markedContractionExpansion :
    (es : List (ForestPair V)) → {q : ℕ} → (Fin q → V) → (Fin q → V) →
      Matrix (Fin q) (Fin q) R → MvPolynomial (ForestPair V) R
  | [], _, b, w, C₀ => (wickMatrixPolynomial b w C₀).det
  | _ :: _, 0, _, _, _ => 0
  | e :: es, q + 1, b, w, C₀ =>
      ∑ i, ∑ j, C ((-1 : R) ^ (i.val + j.val) * markedCovariance e b w C₀ i j) *
        markedContractionExpansion es (b ∘ i.succAbove) (w ∘ j.succAbove)
          (C₀.submatrix i.succAbove j.succAbove)

/-- All-order marked-contraction identity for the actual Wick determinant.
This is an identity of polynomials, so it can be evaluated at every forest
interpolation point and then integrated. -/
theorem wickHistoryDerivative_eq_markedContractionExpansion
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) R) :
    wickHistoryDerivative es (wickMatrixPolynomial b w C₀).det =
      markedContractionExpansion es b w C₀ := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    cases q with
    | zero =>
      simp [wickHistoryDerivative_cons, Matrix.det_isEmpty, markedContractionExpansion]
    | succ q =>
      rw [wickHistoryDerivative_cons, contraction_pderiv_det_minor]
      simp only [pderiv_wickMatrixPolynomial, wickHistoryDerivative_sum,
        wickMatrixPolynomial_submatrix]
      unfold markedContractionExpansion
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show (-1 : MvPolynomial (ForestPair V) R) ^ (i.val + j.val) *
          C (markedCovariance e b w C₀ i j) =
          C ((-1 : R) ^ (i.val + j.val) * markedCovariance e b w C₀ i j) by simp]
      rw [wickHistoryDerivative_C_mul, ih]

/-- Too many contractions vanish, including in the presence of arbitrary
covariance values. This follows from deletion, rather than cancellation. -/
theorem markedContractionExpansion_eq_zero_of_lt
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) R) (hq : q < es.length) :
    markedContractionExpansion es b w C₀ = 0 := by
  induction es generalizing q with
  | nil => simp at hq
  | cons e es ih =>
    cases q with
    | zero => rfl
    | succ q =>
      simp only [markedContractionExpansion]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [ih _ _ _ (by simpa using hq), mul_zero]

end TiltedIsing.Impl.RG
