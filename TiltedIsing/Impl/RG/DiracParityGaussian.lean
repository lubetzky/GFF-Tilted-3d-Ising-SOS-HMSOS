-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.Tactic

/-! # Reflection of the actual Berezin Gaussian functional

The finite-volume Gaussian change of variables.
The functional is the doubled-kernel Berezin functional, including
singular covariances. Invariance is proved on the whole exterior algebra,
not postulated on Wick representatives.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Common scalar multiplication followed by a colour-preserving relabeling
of actual Grassmann generators. Reflection uses `c=i` and `b=w` equal to
the permutation induced by `x↦-x`. -/
@[expose] noncomputable def diracScalarGeneratorMap {n : ℕ}
    (c : ℂ) (b w : Fin n → Fin n) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  c • gaussianGeneratorMap b w

theorem diracScalarGeneratorMap_word {n r s : ℕ} (c : ℂ)
    (b w : Fin n → Fin n) (u : Fin r → Fin n) (v : Fin s → Fin n) :
    ExteriorAlgebra.map (diracScalarGeneratorMap c b w) (gaussianColourWord u v) =
      (c ^ r * c ^ s) • gaussianColourWord (b ∘ u) (w ∘ v) := by
  have hb : diracScalarGeneratorMap c b w ∘ (blackVector ∘ u) =
      fun i => c • blackVector (b (u i)) := by
    funext i
    simp [diracScalarGeneratorMap]
  have hw : diracScalarGeneratorMap c b w ∘ (whiteVector ∘ v) =
      fun i => c • whiteVector (w (v i)) := by
    funext i
    simp [diracScalarGeneratorMap]
  rw [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti, hb, hw,
    AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_mul_smul_comm]
  rfl

/-- Covariance preservation implies invariance of the actual Gaussian
expectation for every polynomial, without invertibility, balance or
distinct-label premises on the insertion. -/
theorem gaussianCovarianceFunctional_scalar_relabel {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (b w : Fin n → Fin n)
    (hC : ∀ i j, c ^ 2 * C (b i) (w j) = C i j) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (diracScalarGeneratorMap c b w)).toLinearMap =
      gaussianCovarianceFunctional C := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, u, v⟩, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, diracScalarGeneratorMap_word, map_smul]
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord, smul_eq_mul]
    have hm : c ^ 2 • C.submatrix (b ∘ u) (w ∘ v) = C.submatrix u v := by
      ext i j
      exact hC (u i) (v j)
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_smul, Fintype.card_fin] at hd
    have hp : c ^ r * c ^ r = (c ^ 2) ^ r := by rw [← mul_pow]; congr 1; ring
    calc
      _ = pairNormalization r * ((c ^ 2) ^ r * (C.submatrix (b ∘ u) (w ∘ v)).det) := by
        rw [← hp]; ring
      _ = _ := by rw [hd]
  · rw [gaussianCovarianceFunctional_unbalanced C _ _ hrs,
      gaussianCovarianceFunctional_unbalanced C _ _ hrs, smul_zero]

/-- The source reflection `ψ(x)↦iψ(-x)` preserves the actual Gaussian
functional whenever the covariance is odd under simultaneous reflection.
-/
theorem diracParity_gaussian_reflection {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → Fin n)
    (hodd : ∀ i j, C (r i) (r j) = -C i j) (F : Algebra n) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r) F) =
      gaussianCovarianceFunctional C F := by
  have hC (i j : Fin n) : Complex.I ^ 2 * C (r i) (r j) = C i j := by
    rw [Complex.I_sq, hodd]
    ring
  exact LinearMap.congr_fun (gaussianCovarianceFunctional_scalar_relabel C Complex.I r r hC) F

/-- Actual translation-covariant kernels inherit simultaneous-reflection
oddness from the source odd propagator. Flavors are carried by `label`.
This is the matrix to which the preceding functional theorem applies.
-/
theorem diracParity_covariance_reflection {n : ℕ}
    (position : Fin n → ℤ × ℤ) (label : Fin n → Fin 2) (r : Fin n → Fin n)
    (hr : ∀ i, position (r i) = -position i) (hl : ∀ i, label (r i) = label i)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor x, g flavor (-x) = -g flavor x) :
    ∀ i j, (if label (r i) = label (r j) then
      g (label (r i)) (position (r i) - position (r j)) else 0) =
      -(if label i = label j then g (label i) (position i - position j) else 0) := by
  intro i j
  rw [hl, hl, hr, hr]
  by_cases h : label i = label j
  · rw [if_pos h, if_pos h, show -position i - -position j = -(position i - position j) by abel, hg]
  · simp [h]

end TiltedIsing.Impl.RG
