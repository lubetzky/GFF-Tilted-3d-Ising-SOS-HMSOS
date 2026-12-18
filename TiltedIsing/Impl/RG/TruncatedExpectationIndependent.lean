-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.Tactic

/-! # Independence of actual Gaussian functionals on covariance blocks

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The Gaussian functional is the actual doubled-kernel
Berezin functional, including at singular interpolation covariances.
Cross-block zero covariances imply factorization; no injectivity of field
labels is required.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Concatenating the ordered pair insertions gives their actual exterior
product, without a sign convention imposed on the Gaussian functional. -/
theorem gaussianPairWord_append {N r s : ℕ}
    (b w : Fin r → Fin N) (b' w' : Fin s → Fin N) :
    (List.ofFn fun i => pair (Fin.append b b' i) (Fin.append w w' i)).prod =
      (List.ofFn fun i => pair (b i) (w i)).prod *
        (List.ofFn fun i => pair (b' i) (w' i)).prod := by
  have h : (fun i => pair (Fin.append b b' i) (Fin.append w w' i)) =
      Fin.append (fun i => pair (b i) (w i)) (fun i => pair (b' i) (w' i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [h, List.ofFn_add, List.prod_append]
  simp

/-- Wick factorization of arbitrary balanced words in two independent
covariance blocks. It is valid even for repeated physical field labels and
for a singular covariance. -/
theorem gaussianCovarianceFunctional_pairWord_independent {N r s : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin r → Fin N) (b' w' : Fin s → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0) :
    gaussianCovarianceFunctional C
      ((List.ofFn fun i => pair (b i) (w i)).prod *
        (List.ofFn fun i => pair (b' i) (w' i)).prod) =
      gaussianCovarianceFunctional C (List.ofFn fun i => pair (b i) (w i)).prod *
        gaussianCovarianceFunctional C (List.ofFn fun i => pair (b' i) (w' i)).prod := by
  rw [← gaussianPairWord_append, gaussianCovarianceFunctional_pairWord,
    gaussianCovarianceFunctional_pairWord, gaussianCovarianceFunctional_pairWord]
  let e : Fin r ⊕ Fin s ≃ Fin (r + s) := finSumFinEquiv
  have he : ((C.submatrix (Fin.append b b') (Fin.append w w')).submatrix e e) =
      Matrix.fromBlocks (C.submatrix b w) 0 0 (C.submatrix b' w') := by
    ext i j
    cases i <;> cases j <;> simp [e, Matrix.fromBlocks, h₁, h₂]
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks_zero₂₁]

/-- Rewriting a colour word in pair order, with the derived normalization
sign; the identity allows repeated labels. -/
theorem gaussianColourWord_eq_pairWord {N r : ℕ}
    (b w : Fin r → Fin N) :
    gaussianColourWord b w =
      pairNormalization r • (List.ofFn fun i => pair (b i) (w i)).prod := by
  rw [gaussianPairWord_eq_colourWord, smul_smul, pairNormalization_mul_self, one_smul]

/-- Independent balanced colour words factor for the actual functional.
The proof retains and cancels the actual exterior reordering signs. -/
theorem gaussianCovarianceFunctional_colourWord_independent {N r s : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin r → Fin N) (b' w' : Fin s → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0) :
    gaussianCovarianceFunctional C (gaussianColourWord b w * gaussianColourWord b' w') =
      gaussianCovarianceFunctional C (gaussianColourWord b w) *
        gaussianCovarianceFunctional C (gaussianColourWord b' w') := by
  rw [gaussianColourWord_eq_pairWord b w, gaussianColourWord_eq_pairWord b' w',
    smul_mul_smul_comm, map_smul, map_smul, map_smul,
    gaussianCovarianceFunctional_pairWord_independent C b w b' w' h₁ h₂]
  simp only [smul_eq_mul]
  ring

end TiltedIsing.Impl.RG
