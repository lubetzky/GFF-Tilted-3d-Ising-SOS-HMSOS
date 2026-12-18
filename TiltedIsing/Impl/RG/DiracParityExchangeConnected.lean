-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import Mathlib.Tactic

/-! # Gaussian symmetries of actual connected coefficients

The logarithmic coefficients here are the actual
Berezin coefficients, with the external exterior algebra retained.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

theorem diracProdMap_inl {n d : ℕ}
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (F : Algebra n) :
    ExteriorAlgebra.map (f.prodMap t)
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
    ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
      (ExteriorAlgebra.map f F) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 1
  ext v <;> simp

theorem diracProdMap_inr {n d : ℕ}
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (F : Algebra d) :
    ExteriorAlgebra.map (f.prodMap t)
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
    ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
      (ExteriorAlgebra.map t F) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 1
  ext v <;> simp

/-- Every actual Gaussian symmetry intertwines the coefficient-valued
Gaussian integral with the corresponding external substitution. -/
theorem externalCovarianceFunctional_naturality_of_invariant {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hf : ∀ F, gaussianCovarianceFunctional C (ExteriorAlgebra.map f F) =
      gaussianCovarianceFunctional C F) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (f.prodMap t) F) =
      ExteriorAlgebra.map t (externalCovarianceFunctional C F) := by
  have h : (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (f.prodMap t)).toLinearMap =
      (ExteriorAlgebra.map t).toLinearMap.comp (externalCovarianceFunctional C) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, e, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      gaussianExternalWord, map_mul, diracProdMap_inl, diracProdMap_inr,
      externalCovarianceFunctional_separated, map_smul, hf]
  exact LinearMap.congr_fun h F

/-- Gaussian symmetry commutes with the actual formal logarithm. -/
theorem diracConnectedCoefficient_naturality {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hf : ∀ F, gaussianCovarianceFunctional C (ExteriorAlgebra.map f F) =
      gaussianCovarianceFunctional C F)
    (V : GaussianExternalAlgebra n d) (order : ℕ) :
    diracConnectedCoefficient C (ExteriorAlgebra.map (f.prodMap t) V) order =
      ExteriorAlgebra.map t (diracConnectedCoefficient C V order) := by
  have hm (k : ℕ) : externalCovarianceFunctional C
      ((ExteriorAlgebra.map (f.prodMap t) V) ^ k) =
      ExteriorAlgebra.map t (externalCovarianceFunctional C (V ^ k)) := by
    rw [← map_pow]
    exact externalCovarianceFunctional_naturality_of_invariant C f t hf _
  simp only [diracConnectedCoefficient, hm, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def]
  · simp

private theorem list_prod_smul {ι : Type*} (l : List ι)
    (a : ι → ℂ) {d : ℕ} (F : ι → Algebra d) :
    (l.map fun i => a i • F i).prod = (l.map a).prod • (l.map F).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Rescaling the input rescales the order-`k` logarithmic coefficient by
the `k`th power. This follows from the actual partition blocks. -/
theorem diracConnectedCoefficient_smul {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (V : GaussianExternalAlgebra n d)
    (c : ℂ) (order : ℕ) :
    diracConnectedCoefficient C (c • V) order =
      c ^ order • diracConnectedCoefficient C V order := by
  have hm {r : ℕ} (a : Fin order → Fin r) :
      (List.ofFn fun j : Fin r => externalCovarianceFunctional C
        ((c • V) ^ (Finset.univ.filter fun i => a i = j).card)).prod =
      c ^ order • (List.ofFn fun j : Fin r => externalCovarianceFunctional C
        (V ^ (Finset.univ.filter fun i => a i = j).card)).prod := by
    simp only [smul_pow, map_smul]
    rw [show (List.ofFn fun j : Fin r => c ^ (Finset.univ.filter fun i => a i = j).card •
        externalCovarianceFunctional C (V ^ (Finset.univ.filter fun i => a i = j).card)) =
        (List.ofFn (fun j : Fin r => j)).map (fun j =>
          c ^ (Finset.univ.filter fun i => a i = j).card •
          externalCovarianceFunctional C (V ^ (Finset.univ.filter fun i => a i = j).card)) by simp [Function.comp_def]]
    rw [list_prod_smul]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
    rw [Finset.prod_pow_eq_pow_sum]
    have hc : (∑ j : Fin r, (Finset.univ.filter fun i => a i = j).card) = order := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := a)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [hc]
  simp only [diracConnectedCoefficient, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [hm]
    simp only [smul_smul]
    congr 1
    ring
  · simp

end TiltedIsing.Impl.RG
