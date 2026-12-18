-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
import Mathlib.Tactic

/-! # Fast Gaussian normalizer on the twisted torus grid

The fast block is indexed by the actual quotient characters with zero cutoff. Its Gaussian
normalizer is the determinant of the corresponding diagonal block. Nonvanishing follows from
the singular-twist law: a zero cutoff forces the actual `rgBerezin` symbol to be nonzero
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The actual fast-mode Gaussian block, in the finite enumeration of the zero-cutoff
quotient characters. Its diagonal entries are the symbols of `rgBerezinTorusKernel`. -/
@[expose] noncomputable def torusFirstStepActualFastGaussianMatrix {T : RGTorusShape}
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (torusFirstStepActualFastModeCount (T := T) C y))
      (Fin (torusFirstStepActualFastModeCount (T := T) C y)) ℂ := by
  let F := TorusFirstStepFastModeIndex T C y
  exact Matrix.diagonal fun i =>
    rgBerezinModeSymbol C.weights y
      ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin F).symm i))

/-- The actual fast Gaussian block has a nonzero determinant, its Berezin integral equals
that determinant, and its reciprocal normalizes the fast Gaussian expectation. -/
theorem torusFirstStep_actualFastGaussianNormalizer
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    ∃ Z : ℂ,
      Z = Matrix.det (torusFirstStepActualFastGaussianMatrix (T := T) C y) ∧
      Z = berezin (torusFirstStepActualFastModeCount (T := T) C y)
        (bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualFastGaussianMatrix (T := T) C y)) ∧
      Z ≠ 0 ∧
      ∃ c : ℂ,
        c * berezin (torusFirstStepActualFastModeCount (T := T) C y)
          (bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
            (torusFirstStepActualFastGaussianMatrix (T := T) C y)) = 1 := by
  classical
  let F := TorusFirstStepFastModeIndex T C y
  let m := torusFirstStepActualFastModeCount (T := T) C y
  let K := torusFirstStepActualFastGaussianMatrix (T := T) C y
  have hsingular := torusFirstStep_singularTwist_actual_rgBerezin
    D β hβ ξ hξ T hT C y hy hy₁ hy₂ (fun _ => 0)
  have hsymbol (i : Fin m) :
      rgBerezinModeSymbol C.weights y
        ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin F).symm i)) ≠ 0 := by
    let j : F := (Fintype.equivFin F).symm i
    let η := (torusFirstStepCharacterModeIndex T).symm j.1
    have hmem : j.1 ∈ torusFirstStepActualFastModeFinset C y := j.2
    have hcut : torusFirstStepActualModeCutoff C y η = 0 := by
      change torusFirstStepActualModeCutoff C y
          ((torusFirstStepCharacterModeIndex T).symm j.1) = 0
      exact (Finset.mem_filter.mp hmem).2
    exact ((hsingular.1 η 1).1 hcut).1
  have hdet : Matrix.det K ≠ 0 := by
    change Matrix.det (Matrix.diagonal (fun i : Fin m =>
      rgBerezinModeSymbol C.weights y
        ((torusFirstStepCharacterModeIndex T).symm ((Fintype.equivFin F).symm i)))) ≠ 0
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact hsymbol i
  have hberezin : berezin m (bilinearExp m K) = Matrix.det K :=
    berezin_exp_bilinear K
  refine ⟨Matrix.det K, rfl, ?_, hdet, ?_⟩
  · simpa [m, K] using hberezin.symm
  · refine ⟨(Matrix.det K)⁻¹, ?_⟩
    rw [hberezin]
    exact inv_mul_cancel₀ hdet

/-! ## Actual fast Gaussian normalizer

Lean statement, verbatim:

```lean
theorem torusFirstStep_actualFastGaussianNormalizer
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    ∃ Z : ℂ,
        Z = Matrix.det (torusFirstStepActualFastGaussianMatrix (T := T) C y) ∧
      Z = berezin (torusFirstStepActualFastModeCount (T := T) C y)
        (bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualFastGaussianMatrix (T := T) C y)) ∧
      Z ≠ 0 ∧
      ∃ c : ℂ,
        c * berezin (torusFirstStepActualFastModeCount (T := T) C y)
          (bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
            (torusFirstStepActualFastGaussianMatrix (T := T) C y)) = 1
```

- Admissible torus data: `D`, `β`, `ξ`, `T`, and their membership proofs scope the actual
  `rgBerezin` symbol and first-integration cutoff.
- Boundary twist: `y`, `hy`, `hy₁`, and `hy₂` are the source's unitary twist conditions.
- Fast modes: `torusFirstStepActualFastModeCount` enumerates exactly those shifted quotient
  characters with zero cutoff; the diagonal entries are their actual `rgBerezinModeSymbol`s.
- Determinant formula and existence: `Z` is the determinant and Berezin Gaussian integral of
  the actual fast block; `Z ≠ 0` follows from the actual singular-twist law, and `c` is its
  reciprocal normalizer.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; the determinant normalization is the finite
  Berezin Gaussian convention at §5.2 [`sec:grassmann-input`].
-/

end TiltedIsing.Impl.RG

end
