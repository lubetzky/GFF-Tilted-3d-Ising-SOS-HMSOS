-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesBalancedChoices
public import TiltedIsing.Impl.RG.FirstTreesCumulantChoices
import Mathlib.Tactic

/-! # Colour scaling of the actual covariance functional

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The integrated Gaussian
functional is invariant under opposite nonzero rescalings of black
and white fields. External fields are retained. This invariance is
proved on the actual Berezin functional, including singular covariances.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Opposite colour scaling preserves the actual covariance functional
on its entire exterior algebra, not merely on paired words. -/
theorem firstTreeCovarianceFunctional_colourScale {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))).toLinearMap =
        gaussianCovarianceFunctional C := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro F ⟨⟨r,s,b,w⟩,rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianColourScale_word, map_smul]
  by_cases h : r = s
  · subst s
    simp [← mul_pow, hc]
  · rw [gaussianCovarianceFunctional_unbalanced C b w h, smul_zero]

/-- Colour scaling acts on integrated generators and fixes the whole
external generator space. -/
@[expose] noncomputable def firstTreeExternalColourMap (n d : ℕ) (c : ℂ) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d) :=
  (gaussianDiagonalScale (gaussianColourWeights n c)).prodMap LinearMap.id

/-- The actual separated external word is homogeneous in the two
integrated colour counts. -/
theorem firstTreeExternalColourMap_word {n d r s t : ℕ}
    (c : ℂ) (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d) :
    ExteriorAlgebra.map (firstTreeExternalColourMap n d c) (gaussianExternalWord b w e) =
      (c^r*(c⁻¹)^s) • gaussianExternalWord b w e := by
  let L := gaussianDiagonalScale (gaussianColourWeights n c)
  have hin : (ExteriorAlgebra.map (firstTreeExternalColourMap n d c)).comp
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))) =
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))).comp
        (ExteriorAlgebra.map L) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
    congr 1
  have hex : (ExteriorAlgebra.map (firstTreeExternalColourMap n d c)).comp
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) := by
    have hlin : (firstTreeExternalColourMap n d c).comp
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
          LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d) := by
      apply LinearMap.ext
      intro x
      change (L 0,x) = (0,x)
      rw [map_zero]
    rw [ExteriorAlgebra.map_comp_map,hlin]
  unfold gaussianExternalWord
  rw [map_mul]
  change ((ExteriorAlgebra.map (firstTreeExternalColourMap n d c)).comp
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))))
        (gaussianColourWord b w) *
    ((ExteriorAlgebra.map (firstTreeExternalColourMap n d c)).comp
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))))
        (ExteriorAlgebra.ιMulti ℂ t e) = _
  rw [hin,hex]
  simp only [AlgHom.comp_apply, L, gaussianColourScale_word, map_smul, smul_mul_assoc]

/-- Opposite integrated-colour scaling preserves the coefficient-valued
actual covariance functional, with arbitrary external coefficients. -/
theorem firstTreeExternalCovarianceFunctional_colourScale {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0) :
    (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (firstTreeExternalColourMap n d c)).toLinearMap =
        externalCovarianceFunctional C := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro F ⟨r,s,t,b,w,e,_,_,rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    firstTreeExternalColourMap_word, map_smul, externalCovarianceFunctional_word]
  by_cases h : r = s
  · subst s
    simp [← mul_pow, hc]
  · rw [gaussianCovarianceFunctional_unbalanced C b w h, zero_smul, smul_zero]

/-- An invariant integrated/external generator map preserves the whole
actual Gaussian cumulant. This helper applies to colour scaling and
retains the original ordered-partition definition. -/
theorem firstTreeCumulant_map_of_functional_invariant
    {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (T : (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d))
    (hT : (externalCovarianceFunctional C).comp (ExteriorAlgebra.map T).toLinearMap =
      externalCovarianceFunctional C) (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map T (X i)) =
      gaussianCovarianceJointCumulant C X := by
  have hm (S : Finset V) : externalCovarianceFunctional C
      (((S.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.map T (X i))).prod) =
      externalCovarianceFunctional C (((S.sort (· ≤ ·)).map X).prod) := by
    have h := LinearMap.congr_fun hT (((S.sort (· ≤ ·)).map X).prod)
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_map,
      Function.comp_def] using h
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment, hm]

end TiltedIsing.Impl.RG
