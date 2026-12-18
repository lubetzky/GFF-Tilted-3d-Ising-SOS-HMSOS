-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityPureSlots
import Mathlib.Tactic

/-! # Scalar changes between two actual Gaussian covariances

Keeping the occurrence labels fixed turns spatial
reflection into a change from `C` to `-C`. Simultaneous multiplication of
the integrated and external generators by `i` intertwines these two
actual Berezin functionals.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Scalar covariance change, on the whole integrated exterior algebra.
-/
theorem gaussianCovarianceFunctional_scalar_change {n : ℕ}
    (C C' : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hC : c ^ 2 • C' = C) :
    (gaussianCovarianceFunctional C').comp
      (ExteriorAlgebra.map (diracScalarGeneratorMap c id id)).toLinearMap =
      gaussianCovarianceFunctional C := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, u, v⟩, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    diracScalarGeneratorMap_word, Function.id_comp, map_smul]
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord,
      smul_eq_mul]
    have hm : c ^ 2 • C'.submatrix u v = C.submatrix u v := by
      ext i j
      exact congrFun (congrFun hC (u i)) (v j)
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_smul, Fintype.card_fin] at hd
    have hp : c ^ r * c ^ r = (c ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    rw [hp]
    calc
      _ = pairNormalization r * ((c ^ 2) ^ r * (C'.submatrix u v).det) := by ring
      _ = _ := by rw [hd]
  · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
      gaussianCovarianceFunctional_unbalanced _ _ _ hrs, smul_zero]

/-- Scalar covariance change with external coefficients retained.
-/
theorem externalCovarianceFunctional_scalar_change {n d : ℕ}
    (C C' : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hC : c ^ 2 • C' = C) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C'
      (ExteriorAlgebra.map (diracJointGeneratorMap c id id) F) =
      ExteriorAlgebra.map (diracScalarGeneratorMap c id id)
        (externalCovarianceFunctional C F) := by
  have hmap : (externalCovarianceFunctional (d := d) C').comp
      (ExteriorAlgebra.map (diracJointGeneratorMap c id id)).toLinearMap =
      (ExteriorAlgebra.map (diracScalarGeneratorMap c id id)).toLinearMap.comp
        (externalCovarianceFunctional C) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, t, b, w, e, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [gaussianExternalWord, map_mul, diracJointGeneratorMap_inl,
      diracJointGeneratorMap_inr, externalCovarianceFunctional_separated,
      externalCovarianceFunctional_separated, map_smul]
    have h := LinearMap.congr_fun
      (gaussianCovarianceFunctional_scalar_change C C' c hC) (gaussianColourWord b w)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    rw [h]
  exact LinearMap.congr_fun hmap F

/-- The actual joint cumulant intertwines scalar covariance changes.
Products of external moments retain their original ordered-partition order.
-/
theorem gaussianCovarianceJointCumulant_scalar_change
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C C' : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hC : c ^ 2 • C' = C) (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C'
      (fun i => ExteriorAlgebra.map (diracJointGeneratorMap c id id) (X i)) =
      ExteriorAlgebra.map (diracScalarGeneratorMap c id id)
        (gaussianCovarianceJointCumulant C X) := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C'
        ((S.sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.map (diracJointGeneratorMap c id id) (X i))).prod =
      ExteriorAlgebra.map (diracScalarGeneratorMap c id id)
        (externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C'
      ((S.sort (· ≤ ·)).map ((ExteriorAlgebra.map
        (diracJointGeneratorMap c id id)) ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact externalCovarianceFunctional_scalar_change C C' c hC _
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def, hm]
  · simp

end TiltedIsing.Impl.RG
