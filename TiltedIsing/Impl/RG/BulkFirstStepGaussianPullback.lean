-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLinearCovariance
public import TiltedIsing.Impl.RG.BulkFirstStepGaussianFubini
import Mathlib.Tactic

/-! # Gaussian pullback for arbitrary finite slow convolutions

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Both colour classes may be arbitrary linear
combinations. The pullback is proved for the actual normalized Berezin
functional, including singular covariance matrices and repeated fields.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Colour-preserving linear field substitution on both colours. -/
noncomputable def firstBulkColourLinearMap {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2*n))).constr ℂ (fun j =>
    if h : j.val < n then ∑ k, B ⟨j.val,h⟩ k • blackVector k
    else ∑ k, W ⟨j.val-n,by omega⟩ k • whiteVector k)

@[simp] theorem firstBulkColourLinearMap_black {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) (i : Fin n) :
    firstBulkColourLinearMap B W (blackVector i) = ∑ k, B i k • blackVector k := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2*n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]; rfl
  rw [he,firstBulkColourLinearMap,Module.Basis.constr_basis]
  simp

@[simp] theorem firstBulkColourLinearMap_white {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) (i : Fin n) :
    firstBulkColourLinearMap B W (whiteVector i) = ∑ k, W i k • whiteVector k := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2*n))) ⟨n+i.val,by omega⟩ := by
    rw [Pi.basisFun_apply]; rfl
  rw [he,firstBulkColourLinearMap,Module.Basis.constr_basis]
  simp only [show ¬n+i.val < n by omega,dite_false,Nat.add_sub_cancel_left]

/-- The actual covariance after a two-colour linear field substitution.
No complex conjugate occurs in a Grassmann covariance pullback. -/
noncomputable def firstBulkColourPullback {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ k, ∑ l, B i k * W j l * C k l

private theorem vector_expansion {m s : ℕ}
    (v : Fin m → GeneratorSpace m) (Q : Fin s → Fin m → ℂ) :
    ExteriorAlgebra.ιMulti ℂ s (fun i => ∑ k, Q i k • v k) =
      ∑ f : Fin s → Fin m, (∏ i, Q i (f i)) •
        ExteriorAlgebra.ιMulti ℂ s (v ∘ f) := by
  change (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap.map_smul_univ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Two-colour determinant expansion, with all repeated labels retained.
The repeated-label determinants vanish by the alternating determinant API. -/
theorem firstBulkDeterminant_both_sums {m q : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin q → Fin m → ℂ) :
    (firstBulkColourPullback C B W).det =
      ∑ f : Fin q → Fin m, ∑ g : Fin q → Fin m,
        ((∏ i, B i (f i)) * (∏ j, W j (g j))) * (C.submatrix f g).det := by
  have hr : firstBulkColourPullback C B W =
      (Matrix.of (fun j i => ∑ k, B i k*(∑ l, W j l*C k l))).transpose := by
    ext i j
    simp only [firstBulkColourPullback,Matrix.transpose_apply,Matrix.of_apply,Finset.mul_sum]
    congr 1
    ext k
    congr 1
    ext l
    ring
  rw [hr,Matrix.det_transpose]
  calc
    _ = ∑ f : Fin q → Fin m, (∏ i, B i (f i)) *
        (Matrix.of (fun j i => ∑ l, W j l*C (f i) l)).det := by
      exact firstTreeDeterminant_column_sums
        (Matrix.of (fun (j : Fin q) (k : Fin m) => ∑ l, W j l*C k l)) B
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      have ht := Matrix.det_transpose (Matrix.of (fun i j : Fin q => ∑ l, W j l*C (f i) l))
      have hd := firstTreeDeterminant_column_sums (C.submatrix f id) W
      calc
        _ = (∏ i, B i (f i)) * (Matrix.of (fun i j => ∑ l, W j l*C (f i) l)).det :=
          congrArg (fun z => (∏ i, B i (f i))*z) ht
        _ = (∏ i, B i (f i)) * (∑ g : Fin q → Fin m,
            (∏ j, W j (g j)) * (C.submatrix f g).det) :=
          congrArg (fun z => (∏ i, B i (f i))*z) hd
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g hg
          ring

/-- Gaussian Wick pullback under actual finite convolutions of both
colours, including all unbalanced words. -/
theorem firstBulkColourFunctional_word {n m r s : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (u : Fin r → Fin n) (v : Fin s → Fin n) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (firstBulkColourLinearMap B W) (gaussianColourWord u v)) =
      gaussianCovarianceFunctional (firstBulkColourPullback C B W) (gaussianColourWord u v) := by
  simp only [gaussianColourWord,map_mul,ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def,firstBulkColourLinearMap_black,firstBulkColourLinearMap_white]
  rw [vector_expansion,vector_expansion]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    smul_smul,map_sum,map_smul]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  change (∑ f : Fin r → Fin m, ∑ g : Fin s → Fin m,
      ((∏ j, W (v j) (g j)) * (∏ i, B (u i) (f i))) •
        gaussianCovarianceFunctional C (gaussianColourWord f g)) =
    gaussianCovarianceFunctional (firstBulkColourPullback C B W) (gaussianColourWord u v)
  simp_rw [mul_comm (∏ j, W (v j) _) (∏ i, B (u i) _)]
  by_cases hrs : r = s
  · subst s
    simp only [gaussianCovarianceFunctional_colourWord,smul_eq_mul]
    have he : (firstBulkColourPullback C B W).submatrix u v =
        firstBulkColourPullback C (fun i => B (u i)) (fun j => W (v j)) := rfl
    rw [he,firstBulkDeterminant_both_sums,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    ring
  · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,smul_zero,
      Finset.sum_const_zero]

/-- Equality of the actual Gaussian functionals on the whole exterior
algebra after arbitrary two-colour finite linear substitution. -/
theorem firstBulkColourFunctional_naturality {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (firstBulkColourLinearMap B W)).toLinearMap =
      gaussianCovarianceFunctional (firstBulkColourPullback C B W) := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r,s,u,v⟩,rfl⟩
  exact firstBulkColourFunctional_word C B W u v

end TiltedIsing.Impl.RG
