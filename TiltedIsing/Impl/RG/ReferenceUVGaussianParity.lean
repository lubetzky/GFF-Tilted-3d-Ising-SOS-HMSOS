-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Even
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Parity preservation under Gaussian integration -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem parityMap_comp_exteriorMap {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) :
    (parityMap N).comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.map f).comp (parityMap M) := by
  simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
    LinearMap.id_comp, LinearMap.comp_id]

private theorem parityMap_exteriorMap {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (x : ExteriorAlgebra ℂ M) :
    parityMap N (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (parityMap M x) := by
  exact DFunLike.congr_fun (parityMap_comp_exteriorMap f) x

private theorem parityMap_externalWord {n d r s t : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d) :
    parityMap (GeneratorSpace n × GeneratorSpace d) (gaussianExternalWord b w e) =
      (-1 : ℂ) ^ (r + s + t) • gaussianExternalWord b w e := by
  simp only [gaussianExternalWord, gaussianColourWord, parityMap_exteriorMap, map_mul,
    parityMap_ιMulti, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, mul_assoc]
  ac_rfl

/-- Contracted pairs remove even degree, including at a singular
Gaussian covariance. An unbalanced integrated word has expectation zero. -/
theorem externalCovarianceFunctional_parityMap {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (parityMap _ X) =
      parityMap _ (externalCovarianceFunctional C X) := by
  change ((externalCovarianceFunctional C).comp (parityMap _).toLinearMap) X =
    ((parityMap _).toLinearMap.comp (externalCovarianceFunctional C)) X
  apply DFunLike.congr_fun
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r, s, t, b, w, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parityMap_externalWord,
    map_smul, externalCovarianceFunctional_word, parityMap_ιMulti]
  by_cases h : r = s
  · subst s
    have hr : Even (r + r) := ⟨r, rfl⟩
    rw [pow_add, hr.neg_one_pow, one_mul, smul_comm]
  · rw [gaussianCovarianceFunctional_unbalanced C b w h]
    simp

/-- The Gaussian functional sends parity-fixed joint polynomials into
the commutative even exterior subalgebra of the surviving probes. -/
theorem externalCovarianceFunctional_even {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d)
    (hX : parityMap _ X = X) : GrassmannEven (externalCovarianceFunctional C X) := by
  rw [grassmannEven_iff_parityMap, ← externalCovarianceFunctional_parityMap, hX]

end TiltedIsing.Impl.RG
