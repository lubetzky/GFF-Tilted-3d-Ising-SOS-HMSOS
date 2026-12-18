-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic

/-! # A Banach-algebra norm on finite external Grassmann carriers

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The left regular representation embeds a finite complex
algebra into matrices. Pulling back their operator norm preserves the
original product and scalar action and makes the algebra complete. This
avoids replacing the external Grassmann coefficients by scalars.
-/

@[expose] public section
open Classical
open scoped Matrix.Norms.Operator
namespace TiltedIsing.Impl.RG

/-- Faithful matrix realization of the original finite complex algebra. -/
noncomputable def firstSourceRegularMatrix (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] :
    A →ₐ[ℂ] Matrix (Fin (Module.finrank ℂ A)) (Fin (Module.finrank ℂ A)) ℂ :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ A)).toAlgHom.comp (Algebra.lmul ℂ A)

theorem firstSourceRegularMatrix_injective (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] : Function.Injective (firstSourceRegularMatrix A) :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ A)).injective.comp Algebra.lmul_injective

/-- Submultiplicative norm from the faithful left regular representation. -/
noncomputable def firstSourceFiniteAlgebraNormedRing (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] : NormedRing A :=
  NormedRing.induced A _ (firstSourceRegularMatrix A) (firstSourceRegularMatrix_injective A)

/-- The pulled-back norm uses exactly the original complex scalar action. -/
noncomputable def firstSourceFiniteAlgebraNormedAlgebra (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] :
    @NormedAlgebra ℂ A _ (firstSourceFiniteAlgebraNormedRing A).toSeminormedRing :=
  NormedAlgebra.induced ℂ A _ (firstSourceRegularMatrix A)

set_option backward.isDefEq.respectTransparency false in
/-- The identity of a nonzero finite complex algebra has norm one. -/
theorem firstSourceFiniteAlgebra_normOne (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [Nontrivial A] :
    @NormOneClass A (firstSourceFiniteAlgebraNormedRing A).toNorm _ := by
  letI : Nonempty (Fin (Module.finrank ℂ A)) :=
    ⟨⟨0,Module.finrank_pos⟩⟩
  exact NormOneClass.induced A _ (firstSourceRegularMatrix A)

set_option backward.isDefEq.respectTransparency false in
/-- Finite dimensionality makes the pulled-back algebra norm complete. -/
theorem firstSourceFiniteAlgebra_complete (A : Type*) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] :
    @CompleteSpace A (firstSourceFiniteAlgebraNormedRing A).toUniformSpace := by
  letI := firstSourceFiniteAlgebraNormedRing A
  letI := firstSourceFiniteAlgebraNormedAlgebra A
  exact FiniteDimensional.complete ℂ A

end TiltedIsing.Impl.RG
