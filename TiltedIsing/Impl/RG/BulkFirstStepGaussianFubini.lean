-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
public import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFunctional
import Mathlib.Tactic

/-! # Integrating the remaining Gaussian fields

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Finite-dimensional Gaussian Fubini is an identity of
the actual normalized Berezin functionals on the entire exterior
algebra. No invertibility, positivity, evenness, or absence of repeated
physical labels is needed. In particular it applies to the exponential
insertion used in the finite-window first integration.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The actual map sending independent fast and slow generators into
two color-preserving blocks of a common Gaussian carrier (the proof of Theorem 5.13 [`thm:bulk-first-step`]).
The two block maps need not be injective. -/
noncomputable def firstBulkGaussianJointMap {N n d : ℕ}
    (b w : Fin n → Fin N) (b' w' : Fin d → Fin N) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] GeneratorSpace N :=
  (gaussianGeneratorMap b w).coprod (gaussianGeneratorMap b' w')

private theorem jointMap_inl {N n d : ℕ}
    (b w : Fin n → Fin N) (b' w' : Fin d → Fin N) :
    (firstBulkGaussianJointMap b w b' w').comp
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      gaussianGeneratorMap b w := by
  ext x
  simp [firstBulkGaussianJointMap]

private theorem jointMap_inr {N n d : ℕ}
    (b w : Fin n → Fin N) (b' w' : Fin d → Fin N) :
    (firstBulkGaussianJointMap b w b' w').comp
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      gaussianGeneratorMap b' w' := by
  ext x
  simp [firstBulkGaussianJointMap]

/-- Gaussian Fubini on every joint insertion: first integrate the fast
fields, then the slow fields, or integrate their independent joint
Gaussian at once. This is an identity of normalized Berezin integrals,
not a definition of the left side by iterated integration. -/
theorem firstBulkGaussian_fubini {N n d : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin n → Fin N) (b' w' : Fin d → Fin N)
    (hcross : ∀ i j, C (b i) (w' j) = 0)
    (hcross' : ∀ i j, C (b' i) (w j) = 0)
    (F : GaussianExternalAlgebra n d) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (firstBulkGaussianJointMap b w b' w') F) =
      gaussianCovarianceFunctional (C.submatrix b' w')
        (externalCovarianceFunctional (C.submatrix b w) F) := by
  let lhs : GaussianExternalAlgebra n d →ₗ[ℂ] ℂ :=
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (firstBulkGaussianJointMap b w b' w')).toLinearMap
  let rhs : GaussianExternalAlgebra n d →ₗ[ℂ] ℂ :=
    (gaussianCovarianceFunctional (C.submatrix b' w')).comp
      (externalCovarianceFunctional (C.submatrix b w))
  have he : lhs = rhs := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r,s,t,u,v,e,_,_,rfl⟩
    change gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (firstBulkGaussianJointMap b w b' w')
        (gaussianExternalWord u v e)) = _
    simp only [gaussianExternalWord,map_mul,
      ← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,
      jointMap_inl,jointMap_inr]
    rw [gaussianCovarianceFunctional_independent C b w b' w' hcross hcross']
    change _ = gaussianCovarianceFunctional (C.submatrix b' w')
      (externalCovarianceFunctional (C.submatrix b w) (gaussianExternalWord u v e))
    rw [externalCovarianceFunctional_word,map_smul,smul_eq_mul]
  exact LinearMap.congr_fun he F

/-- Applying the remaining-field Gaussian integral to a proved fast
integration identity recovers the joint integral. The effective action
may contain an extensive scalar and arbitrary external Grassmann terms.
The fast identity is an input only to this internal algebraic helper. -/
theorem firstBulkGaussian_fubini_of_fast_identity {N n d : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin n → Fin N) (b' w' : Fin d → Fin N)
    (hcross : ∀ i j, C (b i) (w' j) = 0)
    (hcross' : ∀ i j, C (b' i) (w j) = 0)
    (F : GaussianExternalAlgebra n d) (effective : Algebra d)
    (hfast : externalCovarianceFunctional (C.submatrix b w) F = effective) :
    gaussianCovarianceFunctional (C.submatrix b' w') effective =
      gaussianCovarianceFunctional C
        (ExteriorAlgebra.map (firstBulkGaussianJointMap b w b' w') F) := by
  rw [firstBulkGaussian_fubini C b w b' w' hcross hcross',hfast]

end TiltedIsing.Impl.RG
