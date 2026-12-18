-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
public import TiltedIsing.Impl.RG.DiracParityKernelCoefficients
import Mathlib.Tactic

/-! # External linear maps and degree weights in actual cumulants

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Applying an external linear map
commutes with the actual normalized Berezin functional and its
connected coefficients. Uniform external scaling therefore gives the
prescribed `c^|S|` norm weight, rather than changing the covariance.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Map the remaining fields while leaving the integrated fields fixed. -/
@[expose] noncomputable def firstTreeExternalGeneratorMap {n d e : ℕ}
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace n × GeneratorSpace e) :=
  LinearMap.id.prodMap f

private theorem map_inl {n d e : ℕ}
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (F : Algebra n) :
    ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) f)
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e)) F := by
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
  have heq : (firstTreeExternalGeneratorMap (n := n) f).comp
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e) := by
    apply LinearMap.ext
    intro v
    simp [firstTreeExternalGeneratorMap]
  rw [heq]

private theorem map_inr {n d e : ℕ}
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (F : Algebra d) :
    ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) f)
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e))
        (ExteriorAlgebra.map f F) := by
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
  rfl

/-- Actual coefficient-valued Gaussian expectation commutes with every
external linear map, even for singular covariance. -/
theorem firstTreeExternalFunctional_naturality {n d e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) :
    (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) f)).toLinearMap =
      (ExteriorAlgebra.map f).toLinearMap.comp (externalCovarianceFunctional C) := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r,s,t,b,w,v,_,_,rfl⟩
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [gaussianExternalWord,map_mul,map_inl,map_inr,
    externalCovarianceFunctional_separated,externalCovarianceFunctional_separated,map_smul]

/-- The actual ordered-partition cumulant commutes with external linear
maps before extracting any coefficient. -/
theorem firstTreeExternalCumulant_naturality {n d e : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) f) (X i)) =
      ExteriorAlgebra.map f (gaussianCovarianceJointCumulant C X) := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.map (firstTreeExternalGeneratorMap (n := n) f) (X i))).prod =
      ExteriorAlgebra.map f (externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map (firstTreeExternalGeneratorMap f) ∘ X)).prod = _
    rw [← List.map_map,← map_list_prod]
    exact LinearMap.congr_fun (firstTreeExternalFunctional_naturality C f) _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment,hm]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  by_cases hs : Function.Surjective g
  · simp only [hs,ite_true]
    rw [show (List.ofFn fun j : Fin r => ExteriorAlgebra.map f
        (externalCovarianceFunctional C
          (((Finset.univ.filter (fun i => g i = j)).sort (· ≤ ·)).map X).prod)) =
      (List.ofFn fun j : Fin r => externalCovarianceFunctional C
          (((Finset.univ.filter (fun i => g i = j)).sort (· ≤ ·)).map X).prod).map
        (ExteriorAlgebra.map f) by rw [List.map_ofFn]; rfl]
    exact (map_list_prod _ _).symm
  · simp [hs]

/-- The source field-degree weight is exactly external scaling in the
actual cumulant, with no restriction on the complete vertex degrees. -/
theorem firstTreeExternalCumulant_scale_coordinate {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (X : V → GaussianExternalAlgebra n d) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map
        (firstTreeExternalGeneratorMap (n := n) (c • LinearMap.id)) (X i))) =
      c^U.card * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) := by
  rw [firstTreeExternalCumulant_naturality]
  exact diracScalarMap_coordinate c U _

end TiltedIsing.Impl.RG
