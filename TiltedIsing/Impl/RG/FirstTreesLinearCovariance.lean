-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.Tactic

/-! # Actual Gaussian functionals under the fat column transformation

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Linear combinations of black
physical fields become columns of the source white-row covariance.
The covariance pullback is proved on the entire exterior algebra,
including singular covariances and repeated physical labels.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Colour-preserving map with arbitrary finite linear combinations
on the second colour and arbitrary relabeling on the first colour. -/
noncomputable def firstTreeColumnGeneratorMap {n m : ℕ}
    (b : Fin n → Fin m) (Q : Fin n → Fin m → ℂ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2*n))).constr ℂ (fun j =>
    if h : j.val < n then blackVector (b ⟨j.val,h⟩)
    else ∑ k, Q ⟨j.val-n,by omega⟩ k • whiteVector k)

@[simp] theorem firstTreeColumnGeneratorMap_black {n m : ℕ}
    (b : Fin n → Fin m) (Q : Fin n → Fin m → ℂ) (i : Fin n) :
    firstTreeColumnGeneratorMap b Q (blackVector i) = blackVector (b i) := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2*n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]; rfl
  rw [he,firstTreeColumnGeneratorMap,Module.Basis.constr_basis]
  simp

@[simp] theorem firstTreeColumnGeneratorMap_white {n m : ℕ}
    (b : Fin n → Fin m) (Q : Fin n → Fin m → ℂ) (i : Fin n) :
    firstTreeColumnGeneratorMap b Q (whiteVector i) = ∑ k, Q i k • whiteVector k := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2*n))) ⟨n+i.val,by omega⟩ := by
    rw [Pi.basisFun_apply]; rfl
  rw [he,firstTreeColumnGeneratorMap,Module.Basis.constr_basis]
  simp only [show ¬n+i.val < n by omega,dite_false,Nat.add_sub_cancel_left]

/-- The column expansion of an actual determinant, with no rank or
nonzero determinant requirement. -/
theorem firstTreeDeterminant_column_sums {m q : ℕ}
    (C : Matrix (Fin q) (Fin m) ℂ) (Q : Fin q → Fin m → ℂ) :
    (Matrix.of (fun i j => ∑ k, Q j k*C i k)).det =
      ∑ f : Fin q → Fin m, (∏ j, Q j (f j)) *
        (Matrix.of (fun i j => C i (f j))).det := by
  rw [← Matrix.det_transpose]
  have hsum : (fun j => ∑ k : Fin m, (fun i : Fin q => Q j k*C i k)) =
      (fun j i => ∑ k, Q j k*C i k) := by
    funext j i
    exact Finset.sum_apply _ _ _
  change Matrix.detRowAlternating (fun j i => ∑ k, Q j k*C i k) = _
  rw [← hsum]
  change (Matrix.detRowAlternating : (Fin q → ℂ) [⋀^Fin q]→ₗ[ℂ] ℂ).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  have he : (fun j i => Q j (f j)*C i (f j)) =
      fun j => Q j (f j) • (fun i => C i (f j)) := rfl
  rw [he]
  rw [MultilinearMap.map_smul_univ]
  change (∏ j, Q j (f j)) * (Matrix.of (fun j i => C i (f j))).det = _
  congr 1
  exact Matrix.det_transpose (Matrix.of (fun i j => C i (f j)))

private theorem white_expansion {m s : ℕ} (Q : Fin s → Fin m → ℂ) :
    ExteriorAlgebra.ιMulti ℂ s (fun i => ∑ k, Q i k • whiteVector k) =
      ∑ f : Fin s → Fin m, (∏ i, Q i (f i)) •
        ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ f) := by
  change (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap.map_smul_univ _ _

/-- Linear-combination Wick identity for both balanced and unbalanced
words. It is proved from the normalized Berezin Wick identity. -/
theorem firstTreeColumnFunctional_word {n m r s : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) (u : Fin r → Fin n) (v : Fin s → Fin n) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (firstTreeColumnGeneratorMap b Q) (gaussianColourWord u v)) =
      gaussianCovarianceFunctional (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k))
        (gaussianColourWord u v) := by
  simp only [gaussianColourWord,map_mul,ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def,firstTreeColumnGeneratorMap_black,firstTreeColumnGeneratorMap_white]
  rw [white_expansion]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul]
  change (∑ f : Fin s → Fin m, (∏ i, Q (v i) (f i)) •
      gaussianCovarianceFunctional C (gaussianColourWord (b ∘ u) f)) =
    gaussianCovarianceFunctional (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k))
      (gaussianColourWord u v)
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k)) u v]
    simp only [gaussianCovarianceFunctional_colourWord,smul_eq_mul]
    change (∑ f : Fin r → Fin m, (∏ i, Q (v i) (f i)) *
      (pairNormalization r * (C.submatrix (b ∘ u) f).det)) =
      pairNormalization r * (Matrix.of (fun i j => ∑ k, Q (v j) k*C (b (u i)) k)).det
    have hd := firstTreeDeterminant_column_sums
      (Matrix.of (fun i k => C (b (u i)) k)) (fun j k => Q (v j) k)
    calc
      _ = pairNormalization r * (∑ f : Fin r → Fin m,
          (∏ i, Q (v i) (f i)) * (C.submatrix (b ∘ u) f).det) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f hf
        ring
      _ = _ := congrArg (fun z => pairNormalization r*z) hd.symm
  · rw [gaussianCovarianceFunctional_unbalanced
      (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k)) u v hrs]
    apply Finset.sum_eq_zero
    intro f hf
    rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,smul_zero]

/-- Naturality for the actual selected-matrix column transformation,
as an equality on the entire exterior algebra. -/
theorem firstTreeColumnFunctional_naturality {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (firstTreeColumnGeneratorMap b Q)).toLinearMap =
      gaussianCovarianceFunctional (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k)) := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r,s,u,v⟩,rfl⟩
  exact firstTreeColumnFunctional_word C b Q u v

end TiltedIsing.Impl.RG
