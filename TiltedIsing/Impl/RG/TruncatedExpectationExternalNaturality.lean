-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Occurrence lifting with external fields

Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Identifying distinct occurrence labels
with possibly repeated physical field labels pulls back the actual Gaussian
covariance on the whole joint exterior algebra. External generators remain
unchanged, with their original anticommutation signs.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The actual joint generator map for an occurrence-to-physical-field map.
Black and white labels may be identified independently; neither map needs
to be injective. The external generator map is the identity. -/
@[expose] noncomputable def gaussianExternalGeneratorMap {n m d : ℕ}
    (b w : Fin n → Fin m) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace m × GeneratorSpace d) :=
  (gaussianGeneratorMap b w).prodMap LinearMap.id

@[simp] theorem gaussianExternalGeneratorMap_inl {n m d : ℕ}
    (b w : Fin n → Fin m) (v : GeneratorSpace n) :
    gaussianExternalGeneratorMap (d := d) b w (v, 0) =
      (gaussianGeneratorMap b w v, 0) := rfl

@[simp] theorem gaussianExternalGeneratorMap_inr {n m d : ℕ}
    (b w : Fin n → Fin m) (e : GeneratorSpace d) :
    gaussianExternalGeneratorMap b w (0, e) = (0, e) := by
  simp [gaussianExternalGeneratorMap]

/-- Applying the actual joint map to a separated word identifies its
physical labels and retains every external factor. -/
theorem gaussianExternalGeneratorMap_word {n m d r s t : ℕ}
    (b w : Fin n → Fin m) (u : Fin r → Fin n) (v : Fin s → Fin n)
    (e : Fin t → GeneratorSpace d) :
    ExteriorAlgebra.map (gaussianExternalGeneratorMap b w)
      (gaussianExternalWord u v e) = gaussianExternalWord (b ∘ u) (w ∘ v) e := by
  simp only [gaussianExternalWord, gaussianColourWord, map_mul,
    ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  · congr 1 <;> congr 1 <;> funext i <;>
      simp [Function.comp_def, LinearMap.inl_apply]
  · congr 1
    funext i
    simp [Function.comp_def, LinearMap.inr_apply]

/-- Naturality of the full coefficient-valued actual Gaussian functional.
This includes all odd/unbalanced insertions and all repeated labels. -/
theorem externalCovarianceFunctional_naturality {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin n → Fin m) :
    (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (gaussianExternalGeneratorMap b w)).toLinearMap =
      externalCovarianceFunctional (C.submatrix b w) := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro F ⟨r, s, t, u, v, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    gaussianExternalGeneratorMap_word, externalCovarianceFunctional_word]
  have h := LinearMap.congr_fun (gaussianCovarianceFunctional_naturality C b w)
    (gaussianColourWord u v)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    gaussianGeneratorMap_colourWord] at h
  rw [h]

/-- Every actual joint moment lifts to its occurrence covariance. This is
an equality of actual exterior coefficients before coefficient extraction. -/
theorem externalGaussianExpectation_occurrence_lift {n m d : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.det ≠ 0)
    (b w : Fin n → Fin m) (F : GaussianExternalAlgebra n d) :
    externalGaussianExpectation K hK
      (ExteriorAlgebra.map (gaussianExternalGeneratorMap b w) F) =
      externalCovarianceFunctional (K⁻¹.transpose.submatrix b w) F := by
  rw [← externalCovarianceFunctional_eq K hK]
  exact LinearMap.congr_fun (externalCovarianceFunctional_naturality _ b w) F

end TiltedIsing.Impl.RG
