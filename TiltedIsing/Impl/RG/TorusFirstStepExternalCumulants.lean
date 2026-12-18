-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepFastSiteCumulants
import Mathlib.Tactic

/-! # External changes of coordinates after the fast cumulant -/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- An external-field substitution commutes with extraction of the
fast covariance functional, including at any singular slow mode. -/
theorem torusFirstStep_fastFunctional_naturality_of_external {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (L : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) :
    (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L)).toLinearMap =
      (ExteriorAlgebra.map L).toLinearMap.comp (externalCovarianceFunctional C) := by
  let J := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L
  have hinl : J.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e) := by
    apply LinearMap.ext
    intro x
    change (x, L 0) = (x, 0)
    rw [map_zero]
  have hinr : J.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e)).comp L := by
    rfl
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r, s, t, u, v, w, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change externalCovarianceFunctional C (ExteriorAlgebra.map J (gaussianExternalWord u v w)) = _
  rw [gaussianExternalWord, map_mul]
  have h₁ (X : Algebra n) :
      ExteriorAlgebra.map J
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e)) X := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl]
  have h₂ (X : Algebra d) :
      ExteriorAlgebra.map J
        (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e)) (ExteriorAlgebra.map L X) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinr, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]
  rw [h₁, h₂, externalCovarianceFunctional_separated, externalCovarianceFunctional_separated, map_smul]

/-- The actual exterior-valued Gaussian cumulant is natural under a
substitution of the external fields. It keeps each labelled partition
and performs no operation on the retained Gaussian block. -/
theorem torusFirstStep_fastCumulant_naturality_of_external
    {n d e : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (L : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L) (X i)) =
      ExteriorAlgebra.map L (gaussianCovarianceJointCumulant C X) := by
  classical
  let J := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L
  have h (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.map J (X i))).prod =
      ExteriorAlgebra.map L (externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map J ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C L) _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · rw [if_pos hf, if_pos hf, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      h (Finset.univ.filter fun i => f i = j)))
  · simp [hf]

end TiltedIsing.Impl.RG
