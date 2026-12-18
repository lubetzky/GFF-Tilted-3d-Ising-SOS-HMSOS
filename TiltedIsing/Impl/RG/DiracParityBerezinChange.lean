-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityColourExchange
import Mathlib.Tactic

/-! # Linear changes of the actual Berezin integral

Infrastructure for part of the paper. A Gaussian symmetry is proved from
preservation of its quadratic form, rather than inserted into its definition.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The Berezin integral changes by the determinant of the linear map. -/
theorem diracBerezin_map_linear {n : ℕ}
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (F : Algebra n) :
    berezin n (ExteriorAlgebra.map f F) =
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
        (Pi.basisFun ℂ (Fin (2 * n))) f).det * berezin n F := by
  let A := LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
    (Pi.basisFun ℂ (Fin (2 * n))) f
  have hmap : (berezin n).comp (ExteriorAlgebra.map f).toLinearMap = A.det • berezin n := by
    apply LinearMap.ext_on (ExteriorAlgebra.ιMulti_span ℂ (GeneratorSpace n))
    rintro _ ⟨⟨k, v⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_apply_ιMulti, LinearMap.smul_apply, smul_eq_mul]
    by_cases hk : k = 2 * n
    · subst k
      have hm : Matrix.of (f ∘ v) = Matrix.of v * A.transpose := by
        ext i j
        simp only [Matrix.of_apply, Function.comp_apply, Matrix.mul_apply,
          Matrix.transpose_apply, A, LinearMap.toMatrix_apply, Pi.basisFun_repr]
        have hv : v i = ∑ l, v i l • (Pi.basisFun ℂ (Fin (2 * n))) l := by
          simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℂ (Fin (2 * n))).sum_repr (v i)).symm
        conv_lhs => rw [hv]
        simp [Finset.sum_apply, mul_comm]
      have hd : Matrix.det (f ∘ v) = Matrix.det v * A.det := by
        change (Matrix.of (f ∘ v)).det = _
        rw [hm, Matrix.det_mul, Matrix.det_transpose]
        rfl
      simp only [berezin, LinearMap.smul_apply, smul_eq_mul, topCoefficient_ιMulti, hd]
      ring
    · rw [berezin_ιMulti_eq_zero _ hk, berezin_ιMulti_eq_zero _ hk, mul_zero]
  exact LinearMap.congr_fun hmap F

/-- Preservation of the quadratic form forces determinant one, and hence
preserves the actual normalized Gaussian functional on every insertion. -/
theorem diracGaussian_symmetry_of_bilinearForm {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (hf : ExteriorAlgebra.map f (bilinearForm n K) = bilinearForm n K)
    (F : Algebra n) :
    gaussianExpectation K hK (ExteriorAlgebra.map f F) = gaussianExpectation K hK F := by
  have he : ExteriorAlgebra.map f (bilinearExp n K) = bilinearExp n K := by
    simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow, hf]
  let a := (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
    (Pi.basisFun ℂ (Fin (2 * n))) f).det
  have ha : a = 1 := by
    have h := diracBerezin_map_linear f (bilinearExp n K)
    rw [he, berezin_exp_bilinear] at h
    apply mul_right_cancel₀ hK
    change a * K.det = 1 * K.det
    simpa only [one_mul] using h.symm
  unfold gaussianExpectation
  apply congrArg (fun z : ℂ => z / K.det)
  calc
    _ = berezin n (ExteriorAlgebra.map f (F * bilinearExp n K)) := by rw [map_mul (ExteriorAlgebra.map f), he]
    _ = a * berezin n (F * bilinearExp n K) := diracBerezin_map_linear f _
    _ = _ := by rw [ha, one_mul]

end TiltedIsing.Impl.RG
