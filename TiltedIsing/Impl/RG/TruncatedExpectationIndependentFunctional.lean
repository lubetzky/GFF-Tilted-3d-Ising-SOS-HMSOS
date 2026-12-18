-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationIndependentWords
import Mathlib.Tactic

/-! # Block independence on the whole actual exterior algebra

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Colour words span the entire integrated exterior algebra,
so the word-level block calculation implies an identity for arbitrary
insertions, including all odd and unbalanced terms. The covariance can be
singular. The conclusion is about normalized Berezin functionals, not a
factorization hypothesis attached to the source cumulant theorem.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Independent-block multiplicativity on arbitrary actual insertions.
Cross-covariance zero is the defining property of independent blocks;
no parity, balance, or label-injectivity premise is needed. -/
theorem gaussianCovarianceFunctional_maps_mul {N n m : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin n → Fin N) (b' w' : Fin m → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0)
    (F : Algebra n) (G : Algebra m) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (gaussianGeneratorMap b w) F *
        ExteriorAlgebra.map (gaussianGeneratorMap b' w') G) =
      gaussianCovarianceFunctional C (ExteriorAlgebra.map (gaussianGeneratorMap b w) F) *
        gaussianCovarianceFunctional C (ExteriorAlgebra.map (gaussianGeneratorMap b' w') G) := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    trivial
  have hG : G ∈ Submodule.span ℂ (gaussianColourWords m) := by
    rw [gaussianColourWords_span]
    trivial
  induction hF, hG using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨⟨r, s, u, v⟩, rfl⟩ := hx
    obtain ⟨⟨r', s', u', v'⟩, rfl⟩ := hy
    simp only [gaussianGeneratorMap_colourWord]
    exact gaussianCovarianceFunctional_colourWords_independent C _ _ _ _
      (fun i j => h₁ (u i) (v' j)) (fun i j => h₂ (u' i) (v j))
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simp only [map_add, add_mul, hx, hy]
  | add_right x y z _ _ _ hx hy => simp only [map_add, mul_add, hx, hy]
  | smul_left c x y _ _ h => simp only [map_smul, smul_mul_assoc, h]
  | smul_right c x y _ _ h => simp only [map_smul, mul_smul_comm, h]

/-- The actual joint expectation equals the product of actual marginal
Gaussian expectations on the two independent covariance blocks. This is a
functional identity on the whole exterior algebras, at arbitrary singular
covariances and arbitrary colour-preserving field maps. -/
theorem gaussianCovarianceFunctional_independent {N n m : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b w : Fin n → Fin N) (b' w' : Fin m → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0)
    (F : Algebra n) (G : Algebra m) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (gaussianGeneratorMap b w) F *
        ExteriorAlgebra.map (gaussianGeneratorMap b' w') G) =
      gaussianCovarianceFunctional (C.submatrix b w) F *
        gaussianCovarianceFunctional (C.submatrix b' w') G := by
  rw [gaussianCovarianceFunctional_maps_mul C b w b' w' h₁ h₂]
  have hF := congrArg (fun f : Algebra n →ₗ[ℂ] ℂ => f F)
    (gaussianCovarianceFunctional_naturality C b w)
  have hG := congrArg (fun f : Algebra m →ₗ[ℂ] ℂ => f G)
    (gaussianCovarianceFunctional_naturality C b' w')
  exact congrArg₂ (· * ·) hF hG

end TiltedIsing.Impl.RG
